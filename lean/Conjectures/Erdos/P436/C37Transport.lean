import Mathlib
import Conjectures.Erdos.P436.C32Levels
import Conjectures.Erdos.P436.C33CentralLift
import Conjectures.Erdos.P436.C36Witness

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

-- Chowla.Extract.Quantitative
/-! # A dyadic calibration of the extraction costs

For energy greater than twice 2⁻ᵘ, the cube length may be chosen
of order 2ᵘ. If H/J is at most 2ᵛ, the sieve depth is linear in u+v+1.
The required log prime scale is quadratic in u+v+1. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve

variable {P J H R s K u v : ℕ} {B : ℤ → ℂ}

/-- The combinatorial constant in the fraction of repeated vertices. -/
def diagonalCost (s : ℕ) : ℕ := (2^s * (2^s*s)) * (s+1)^(s+1)

theorem diagonals_small (hk : diagonalCost s * 2^u < K) :
    ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < (2⁻¹:ℝ)^u := by
  have hK := Nat.zero_lt_of_lt hk
  have hp := card_cube_pos s hK
  have hm : (diagonals s K).card * K ≤ diagonalCost s * Nat.card (Reverse.Cube s K) := by
    calc
      _ ≤ 2^s * (2^s*s) * K^s * K := Nat.mul_le_mul_right K (card_diagonals_le s K)
      _ = 2^s * (2^s*s) * K^(s+1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 2^s * (2^s*s) * ((s+1)^(s+1) * Nat.card (Reverse.Cube s K)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hK)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ (diagonalCost s : ℝ) / K := by
      rw [div_le_div_iff₀ hp (by positivity)]
      exact_mod_cast hm
    _ < _ := by
      rw [inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hk

def precision (u v : ℕ) := 2*u + v + 18

lemma precision_le (u v : ℕ) :
    (2⁻¹:ℝ)^precision u v ≤ ((2⁻¹:ℝ)^u)^2 / (2 * patternCost ((2:ℝ)^v+1)) := by
  have hv := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := v)
  have hc : 2 * patternCost ((2:ℝ)^v+1) ≤ 2^v * 2^18 := by
    unfold patternCost sampleCost
    linarith only [hv]
  have hh := patternCost_pos (show 0 < (2:ℝ)^v+1 by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2⁻¹:ℝ)^precision u v * (2^v * 2^18) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [precision, mul_comm 2 u, pow_add, pow_add, pow_mul]
      simp only [inv_pow]
      field_simp

/-- With u and v allowed to grow independently, the precision is
linear and the normalization loss is polynomial in the sieve depth. -/
theorem calibrated_rows (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u v R K P J H : ℕ} {B : ℤ → ℂ},
      diagonalCost s * 2^u < K → C * (precision u v + 1) ≤ R →
      threshold (2^s) R ≤ P → 200^4 ≤ P → 200^4 ≤ J → 2*K*J ≤ H →
      (H:ℝ) ≤ 2^v * (J:ℝ) → Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
      2*(2⁻¹:ℝ)^u ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B →
      ((2⁻¹:ℝ)^precision u v / loss (2^s) R) ^ (2^(2^s)) <
        rows (2^s) (padded (P*H) J) (primes J) B := by
  obtain ⟨C,hC,he⟩ := calibrate_loss (by positivity : 0 < (2:ℕ)^s)
  refine ⟨C,hC,?_⟩
  intro u v R K P J H B hK hCR hP hp hj hH hA hsup hB hlarge
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hCR
  have hl := loss_pos (2^s) hR
  have h := band_rows_lower hs (Nat.zero_lt_of_lt hK) hR hP hp hj hH (by positivity)
    hA hsup hB (by positivity : 0 < (2⁻¹:ℝ)^u)
    (fun hq => (he _ _ hCR hP hq 0 _).trans (precision_le u v))
    (diagonals_small hK) hlarge
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (precision_le u v) hl.le) _) h

end Chowla.Extract
end
end

-- Chowla.Extract.Atoms
/-! # Short progression tests pulled back from local words

The only direct estimate needed is the single-atom implication. The
correlation bound then passes to arbitrary closed convex mixtures. The
underlying row is selected once for all t in the short progression. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical

namespace Chowla.Extract
open Chowla.Reverse Chowla.Levels Chowla.Raise

variable {N L K s p j : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ}
  {δ τ : ℝ} {W : IntegerWaves}

def Direct (W : IntegerWaves) (s K : ℕ) (δ τ : ℝ) : Prop :=
  ∀ (F U : ℤ → ℂ), (∀ x ∈ window K, ‖F x‖ ≤ 1) → U ∈ W.atoms →
    δ ≤ ‖finiteCorrelation (window K) F U‖ → τ ≤ finiteSupportGowersNorm s (window K) F

/-- This formulation asks only about values inside the original finite word. -/
def HasRows (W : IntegerWaves) (N : ℕ) (S : Finset ℕ) (C : ℕ → ℤ → ℂ) : Prop :=
  ∀ p ∈ S, ∀ b : Fin p, ∃ a ∈ W.toWaves.hull, ∀ n ∈ window N,
    n.toNat % p = b.val → C p n = a (n.toNat / p)

private lemma corr_hull {V : Waves} (F : ℤ → ℂ) (K : ℕ) (r : ℤ → ℕ)
    {a : Word} (ha : a ∈ V.hull) {c : ℝ}
    (h : ∀ U ∈ V.atoms, ‖finiteCorrelation (window K) F (fun t => U (r t))‖ ≤ c) :
    ‖finiteCorrelation (window K) F (fun t => a (r t))‖ ≤ c := by
  let ℓ (U : Word) := finiteCorrelation (window K) F (fun t => U (r t))
  have hℓ : Continuous ℓ := by
    unfold ℓ finiteCorrelation
    simp only [expect_eq_sum_div_card]
    refine Continuous.div_const (continuous_finsetSum _ fun t _ => ?_) _
    exact continuous_const.mul (continuous_apply _).star
  have hlin (u v : ℝ) (x y : Word) :
      ℓ (u • x + v • y) = u • ℓ x + v • ℓ y := by
    simp only [ℓ, finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal, mul_expect,
      ← expect_add_distrib]
    exact expect_congr rfl fun t _ => by ring
  let A := {U : Word | ‖ℓ U‖ ≤ c}
  have hA : V.atoms ⊆ A := fun U hU => h U hU
  have hc : IsClosed A := isClosed_le hℓ.norm continuous_const
  have hv : Convex ℝ A := by
    intro x hx y hy u v hu hv huv
    change ‖ℓ x‖ ≤ c at hx
    change ‖ℓ y‖ ≤ c at hy
    change ‖ℓ (u • x + v • y)‖ ≤ c
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      congrArg (fun t : ℝ => t * c) huv]
  exact closedConvexHull_min hA hv hc ha

private lemma congr_pair (hsup : Supported N B) (K p j : ℕ) (x : ℤ) (F G : ℤ → ℂ)
    (he : ∀ t ∈ window K, x + (p:ℤ) * j * t ∈ window N → F t = G t) :
    finiteCorrelation (window K) (slice p j x B) F =
      finiteCorrelation (window K) (slice p j x B) G := by
  unfold finiteCorrelation
  refine expect_congr rfl fun t ht => ?_
  by_cases h : x + (p:ℤ) * j * t ∈ window N
  · rw [he _ ht h]
  · simp only [slice, hsup _ h, zero_mul]

theorem HasRows.detect (hc : HasRows W N S C)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Direct W s K δ τ) (hp : p ∈ S) (hp' : 0 < p) (hj : 0 < j) (x : ℤ) :
    Detects s K δ τ (slice p j x B) (slice p j x (C p)) := by
  have hn : (p:ℤ) ≠ 0 := by positivity
  have hr := Int.emod_lt_of_pos x (show 0 < (p:ℤ) by positivity)
  let b : Fin p := ⟨(x % (p:ℤ)).toNat, by omega⟩
  obtain ⟨a, ha, he⟩ := hc _ hp b
  let r (t : ℤ) := (x + (p:ℤ)*j*t).toNat / p
  have heq : finiteCorrelation (window K) (slice p j x B) (slice p j x (C p)) =
      finiteCorrelation (window K) (slice p j x B) (fun t => a (r t)) := by
    refine congr_pair hsup _ _ _ _ _ _ (fun t _ ht => he _ ht ?_)
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_emod, Int.toNat_of_nonneg (mem_Ico.mp ht).1,
      mul_assoc, Int.add_mul_emod_self_left]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hn)).symm
  unfold Detects
  rw [heq, ← le_div_iff₀' (pow_pos hτ (2^s))]
  apply corr_hull _ _ _ ha
  rintro _ ⟨U,hU,rfl⟩
  let V (t : ℤ) := U (x/(p:ℤ) + j*t)
  have hv : V ∈ W.atoms := W.affine _ j hj hU
  have hf : ∀ t ∈ window K, ‖slice p j x B t‖ ≤ 1 := fun _ _ => hB _
  have hw := detects_of_direct hs hK hδ hτ.le hf (fun t _ => W.bound hv t)
    (hd _ _ hf hv)
  have hx : finiteCorrelation (window K) (slice p j x B) (fun t => U (r t)) =
      finiteCorrelation (window K) (slice p j x B) V := by
    refine congr_pair hsup _ _ _ _ _ _ ?_
    intro t _ ht
    unfold r V
    rw [Int.natCast_ediv, Int.toNat_of_nonneg (mem_Ico.mp ht).1,
      mul_assoc, Int.add_mul_ediv_left _ _ hn]
  rw [hx, le_div_iff₀' (pow_pos hτ (2^s))]
  exact hw

/-- A correlation with arbitrary mixtures of local words gives an energy
bound independent of K whenever the single-atom estimate is uniform in K. -/
theorem HasRows.energy (hc : HasRows W N S C)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Direct W s K δ τ) (hN : 0 < N) (hS : S.Nonempty) (hT : T.Nonempty)
    (hL : L ≤ N) (hp : ∀ p ∈ S, 0 < p) (hj : ∀ j ∈ T, 0 < j)
    (hspan : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hl : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x)‖) :
    2 * (τ^(2^s) * δ) ≤ Extract.energy s K N L S T B :=
  energy_of_corr hsup hN hK hS hT hL hspan hδ hτ.le
    (fun p hp₀ j hj₀ x _ => hc.detect hsup hB hs hK hδ hτ hd hp₀ (hp p hp₀) (hj j hj₀) x) hl

/-- Extend a finite family of words to integer arguments by zero. -/
def extend (v : ∀ _p : S, Fin N → ℂ) (p : ℕ) (n : ℤ) : ℂ :=
  if hp : p ∈ S then
    if hn : 0 ≤ n ∧ n < N then v ⟨p,hp⟩ ⟨n.toNat,by omega⟩ else 0
  else 0

theorem hasRows_of_localRows {v : ∀ _p : S, Fin N → ℂ}
    (h : Raise.LocalRows W.toWaves S N 1 v) : HasRows W N S (extend v) := by
  intro p hp b
  obtain ⟨x,⟨a,ha,rfl⟩,hx⟩ := h ⟨p,hp⟩ b
  refine ⟨a,ha,?_⟩
  intro n hn hb
  obtain ⟨hu,hv⟩ := mem_Ico.mp hn
  let i : Fin N := ⟨n.toNat,by omega⟩
  have hi := hx i hb
  rw [one_smul] at hi
  rw [extend, dite_eq_left hp, dite_eq_left ⟨hu,hv⟩]
  exact hi

end Chowla.Extract
end
end

-- Chowla.Extract.High
/-! # Extracting the transposed progressions at the first scale

The initial correlation is the one on the original word of length P H.
The tested order is s. The order of the extracted progressions is 2^s.
All parameters in the loss are given before the length of the word. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise

variable {s u K P J H R d : ℕ} {B : ℤ → ℂ} {δ τ : ℝ} {W : IntegerWaves}

def shortLength (d u : ℕ) : ℕ := 2^(u+d)

def auxStep (H K : ℕ) : ℕ := H / (4*K)

def transposeDepth (c d u : ℕ) : ℕ := c * (precision u (u+d+3)+1)

def transposeGain (s c d u : ℕ) : ℝ :=
  ((2⁻¹:ℝ)^precision u (u+d+3) / loss (2^s) (transposeDepth c d u)) ^ (2^(2^s))

theorem transposeGain_pos {c : ℕ} (hc : 0 < c) (s d u : ℕ) :
    0 < transposeGain s c d u := by
  have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
  have hl := loss_pos (2^s) hr
  unfold transposeGain
  positivity

theorem auxStep_bounds (hK : 0 < K) (hH : 200^4 * (4*K) ≤ H) :
    200^4 ≤ auxStep H K ∧ 4*K*auxStep H K ≤ H ∧ H ≤ 8*K*auxStep H K := by
  have ha : 200^4 ≤ auxStep H K := (Nat.le_div_iff_mul_le (by positivity)).mpr hH
  have hb : H < (4*K)*(auxStep H K + 1) := by
    have hh := Nat.mod_add_div H (4*K)
    have hm := Nat.mod_lt H (by positivity : 0 < 4*K)
    unfold auxStep
    rw [mul_add, mul_one]
    omega
  have hc : auxStep H K + 1 ≤ 2 * auxStep H K := by omega
  refine ⟨ha,Nat.mul_div_le _ _,hb.le.trans ?_⟩
  exact (Nat.mul_le_mul_left (4*K) hc).trans_eq (by ring)

private theorem high_energy {v : ∀ _p : primes P, Fin (P*H) → ℂ}
    (hs : 0 < s) (hK : 0 < K) (hp : 200^4 ≤ P) (hj : 200^4 ≤ J)
    (hpad : 4*K*J ≤ H) (hsup : Supported (P*H) B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Direct W s K δ τ)
    (hv : Raise.LocalRows W.toWaves (primes P) (P*H) 1 v)
    (hc : 4*δ ≤ ‖finiteCorrelation (window (P*H)) B
      (fun x => 𝔼 p ∈ primes P, extend v p x)‖) :
    2 * (τ^(2^s) * δ) ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hpad
  have hL : 4*P*J*K ≤ P*H := by
    rw [show 4*P*J*K = P*(4*K*J) by ring]
    exact Nat.mul_le_mul_left _ hpad
  exact (hasRows_of_localRows hv).energy hsup hB hs hK hδ hτ hd (Nat.mul_pos hp' hH)
    (band_nonempty hp) (band_nonempty hj) hL (fun _ h => (mem_primes.mp h).2.pos)
    (fun _ h => (mem_primes.mp h).2.pos) (displacement K) hc

def orderOffset (s : ℕ) : ℕ := Nat.log 2 (diagonalCost s) + 1

/-- All short lengths, the auxiliary scale, and the sieve depth are chosen
before B and the local tests. The direct implication is needed only at the
chosen short length, and only on individual atoms. -/
theorem high_zero (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {δ τ : ℝ} {B : ℤ → ℂ}
      {v : ∀ _p : primes P, Fin (P*H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200^4 * (4*K) ≤ H → 200^4 ≤ P → threshold (2^s) R ≤ P →
      Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      Raise.LocalRows W.toWaves (primes P) (P*H) 1 v →
      4*δ ≤ ‖finiteCorrelation (window (P*H)) B (fun x => 𝔼 p ∈ primes P, extend v p x)‖ →
      transposeGain s c d u < rows (2^s) (padded (P*H) J) (primes J) B := by
  obtain ⟨c,hc,hcal⟩ := calibrated_rows hs
  refine ⟨c,hc,?_⟩
  intro u P H W δ τ B v d K J R hH hp hP hsup hB hδ hτ hcost hd hv hcorr
  have hK : 0 < K := by unfold K shortLength; positivity
  have hd' : diagonalCost s < 2^d :=
    Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) _
  have hk : diagonalCost s * 2^u < K := by
    rw [show K = 2^d * 2^u by unfold K shortLength; rw [Nat.add_comm, pow_add]]
    exact Nat.mul_lt_mul_of_pos_right hd' (by positivity)
  obtain ⟨hj,hpad,hupper⟩ := auxStep_bounds hK hH
  have hlow : 2*K*J ≤ H := (Nat.mul_le_mul_right J
    (Nat.mul_le_mul_right K (by decide : 2 ≤ 4))).trans hpad
  have hratio : (H:ℝ) ≤ 2^(u+d+3) * (J:ℝ) := by
    have he : 2^(u+d+3) = 8*K := by
      unfold K shortLength
      rw [pow_add, Nat.mul_comm]
      rfl
    exact_mod_cast (show H ≤ 2^(u+d+3)*J by rw [he]; exact hupper)
  have hen := high_energy hs hK hp hj hpad hsup hB hδ hτ hd hv hcorr
  exact hcal hk (le_refl R) hP hp hj hlow hratio hsup hB
    ((mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)).trans hen)

end Chowla.Extract
end
end

-- Chowla.Extract.Finite
/-! # Weighted extraction on finite blocks

Pass to the uniform prime band by diluting each test individually and
setting all unused tests to zero. The loss is at most the largest ratio
of a prime weight to its mass under the uniform law on the whole band. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical ComplexConjugate

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy Chowla.Entropy.Row Chowla.Levels

variable {N P s : ℕ} {S T : Finset ℕ} {D : ℝ} {w : S → ℝ} {W : IntegerWaves}
  {B : Fin N → ℂ} {v : ∀ _p : S, Fin N → ℂ}

/-- Pad a finite block by zero on both sides. -/
def padWord (B : Fin N → ℂ) (x : ℤ) : ℂ :=
  if h : 0 ≤ x ∧ x < N then B ⟨x.toNat,by omega⟩ else 0

theorem padWord_supported (B : Fin N → ℂ) : Supported N (padWord B) := by
  intro x hx
  exact dite_eq_right (fun h => hx (mem_Ico.mpr h))

theorem padWord_bound (hB : ∀ i, ‖B i‖ ≤ 1) (x : ℤ) : ‖padWord B x‖ ≤ 1 := by
  unfold padWord
  split
  · exact hB _
  · simp

@[simp] theorem padWord_apply (i : Fin N) : padWord B (i.val : ℤ) = B i := by
  rw [padWord, dite_eq_left (by omega)]
  simp

theorem padWord_pair (B : Fin N → ℂ) (C : ℤ → ℂ) :
    finiteCorrelation (window N) (padWord B) C = pair B (fun i => C i.val) := by
  have hw : (window N).card = N := by rw [Reverse.window, Int.card_Ico]; omega
  simp only [finiteCorrelation, expect_eq_sum_div_card, hw, pair, cav, uniformLaw,
    Fintype.card_fin, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_sum,
    div_eq_inv_mul, Complex.star_def]
  symm
  apply congrArg ((N:ℂ)⁻¹ * ·)
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_Ico.mpr (by omega)
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro x hx
    have := mem_Ico.mp hx
    exact ⟨⟨x.toNat,by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro i _
    simp only [padWord_apply]

def dilute (T : Finset ℕ) (D : ℝ) (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ)
    (p : T) (n : Fin N) : ℂ :=
  if hp : p.val ∈ S then
    ((T.card : ℝ) * w ⟨p,hp⟩ / D) • v ⟨p,hp⟩ n
  else 0

theorem dilute_localRows (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, (T.card : ℝ) * w p ≤ D) (hv : LocalRows W.toWaves S N 1 v) :
    LocalRows W.toWaves T N 1 (dilute T D w v) := by
  intro p b
  by_cases hp : p.val ∈ S
  · obtain ⟨a,ha,he⟩ := hv ⟨p,hp⟩ b
    let t := (T.card : ℝ) * w ⟨p,hp⟩ / D
    have ht : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) hD.le
    have ht' : t ≤ 1 := (div_le_one hD).mpr (hcap _)
    refine ⟨t • a, (ha.scale t).mono (by simpa) (by simpa), ?_⟩
    intro n hn
    rw [dilute, dite_eq_left hp, he _ hn]
    rfl
  · refine ⟨0,Waves.Scaled.zero _ _,?_⟩
    intro n _
    rw [dilute, dite_eq_right hp]
    rfl

theorem dilute_mean (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (n : Fin N) :
    (D:ℂ) * (𝔼 p ∈ T, extend (dilute T D w v) p n.val) =
      cav w (fun p => v p n) := by
  have htc : (T.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  have hdc : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  let F (p : ℕ) := extend (dilute T D w v) p n.val
  have hz : ∀ p ∈ T, p ∉ S → F p = 0 := by
    intro p hp h
    unfold F
    rw [extend, dite_eq_left hp, dite_eq_left (by omega), dilute, dite_eq_right h]
  rw [expect_eq_sum_div_card, ← sum_subset hst hz, ← sum_coe_sort S F, sum_div, mul_sum, cav]
  refine sum_congr rfl fun p _ => ?_
  unfold F
  rw [extend, dite_eq_left (hst p.property), dite_eq_left (by omega), dilute,
    dite_eq_left p.property, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp only [Int.toNat_natCast, Fin.eta]
  field_simp

theorem dilute_pair (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (B : Fin N → ℂ) :
    D * ‖finiteCorrelation (window N) (padWord B)
          (fun x => 𝔼 p ∈ T, extend (dilute T D w v) p x)‖ =
      ‖pair B (fun n => cav w (fun p => v p n))‖ := by
  have hd : ‖(D:ℂ)‖ = D := by rw [Complex.norm_real, Real.norm_of_nonneg hD.le]
  rw [padWord_pair]
  conv_lhs => lhs; rw [← hd]
  rw [← norm_mul]
  apply congrArg norm
  rw [pair, pair, ← mul_cav]
  refine cav_congr fun n => ?_
  rw [← dilute_mean hD hst hT w v n, map_mul, Complex.conj_ofReal, mul_left_comm]

end Chowla.Extract
end
end

-- Chowla.Extract.Weighted
/-! # The transposed progressions from a finite weighted prime average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy.Row Chowla.Levels

variable {s P : ℕ} {S : Finset ℕ} {D : ℝ}

/-- The reciprocal weights have density at most twice the inverse
proportion of retained primes. -/
theorem band_weight_cap (hS : S ⊆ primes P) (hD : 0 < D)
    (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card) (p : S) :
    ((primes P).card:ℝ) * Band.weight S p.val ≤ D := by
  have hprime : ∀ q ∈ S, Nat.Prime q := fun q hq => (mem_primes.mp (hS hq)).2
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr (hprime _ p.property).pos
  have hm := Band.mass_pos hprime ⟨p,p.property⟩
  have he : (S.card:ℝ) ≤ 2 * (p.val:ℝ) * Band.mass S := by
    calc
      _ = ∑ q ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ q ∈ S, 2 * (p.val:ℝ) * (1 / (q:ℝ)) := by
        refine sum_le_sum fun q hq => ?_
        rw [← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (hprime q hq).pos)]
        exact_mod_cast ((mem_primes.mp (hS hq)).1.2.le).trans
          (Nat.mul_le_mul_left 2 (mem_primes.mp (hS p.property)).1.1)
      _ = _ := by rw [← mul_sum, Band.mass]
  rw [Band.weight, ← mul_div_assoc, mul_one, div_le_iff₀ (mul_pos hp hm)]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  exact hcount.trans ((mul_le_mul_of_nonneg_left he hD.le).trans_eq (by ring))

/-- Quantitative weighted first-scale extraction. The support of the
prime measure may be a strict subset of the full dyadic band. -/
theorem high_finite (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200^4 * (4*K) ≤ H → 200^4 ≤ P → threshold (2^s) R ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      transposeGain s c d u < rows (2^s) (padded (P*H) J) (primes J) (padWord B) := by
  obtain ⟨c,hc,h⟩ := high_zero hs
  refine ⟨c,hc,?_⟩
  intro u P H W D δ τ S w B v d K J R hH hp hP hS hD hw hcap hB hδ hτ hcost hd hv hcorr
  refine h hH hp hP (padWord_supported B) (padWord_bound hB) hδ hτ hcost hd
    (dilute_localRows hD hw hcap hv) ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hp), show D*(4*δ) = 4*D*δ by ring]
  exact hcorr

end Chowla.Extract
end
end

-- Chowla.Transport.RationalMatrix
/-! # Coefficient and denominator growth under rectangular rational matrices -/

noncomputable section
noncomputable section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q d H : ℕ}

lemma grid_iff : x ∈ realDenominatorGrid q ↔ OnGrid q x := by
  constructor
  · rintro ⟨a, ha⟩ i
    exact ⟨a i, congrFun ha i⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

lemma array_whole [Fintype ι] (a : ι → ℚ) (i : ι) :
    Whole ((arrayDenominator a : ℝ) * (a i : ℝ)) := by
  classical
  refine ⟨clearedArray a i, ?_⟩
  exact_mod_cast (clearedArray_cast a i)

def coordSmooth (d H : ℕ) (E : ℝ) := (d:ℝ)*H*E

def coordGrid (d H q : ℕ) := H^(d*d)*q

section
variable [Fintype ι] (m : ι → κ → ℚ)
    (hm : ∀ i j, RationalHeightLE (m i j) H)
    (hr : ∀ j, y j = ∑ i, x i * (m i j : ℝ))
    (hd : Fintype.card ι ≤ d)

include hm hr hd in
theorem matrix_smooth {k : ℕ} {N E : ℝ} (hN : 0 ≤ N) (hE : 0 ≤ E)
    (hx : Smooth (fun _ => k) N E x) :
    Smooth (fun _ => k) N (coordSmooth d H E) y := by
  intro j
  rw [hr]
  calc
    _ ≤ (∑ i, |x i * (m i j : ℝ)|) * N^k :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hN _)
    _ ≤ ∑ _ : ι, (H:ℝ) * E := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm |x i|, mul_assoc]
      exact mul_le_mul (hm i j).abs_real_le (hx i)
        (mul_nonneg (abs_nonneg _) (pow_nonneg hN _)) (Nat.cast_nonneg _)
    _ = coordSmooth (Fintype.card ι) H E := by simp [coordSmooth, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)) hE

include hm hr hd in
theorem matrix_grid [Fintype κ] (hd' : Fintype.card κ ≤ d) (hH : 1 ≤ H)
    (hq : 0 < q) (hx : OnGrid q x) :
    ∃ r, 0 < r ∧ r ≤ coordGrid d H q ∧ OnGrid r y := by
  let a : ι × κ → ℚ := fun ij => m ij.1 ij.2
  refine ⟨arrayDenominator a * q, Nat.mul_pos (arrayDenominator_pos _) hq, ?_, ?_⟩
  · apply Nat.mul_le_mul_right
    apply (arrayDenominator_le a (H := H) (fun ij => (hm ij.1 ij.2).2)).trans
    rw [Fintype.card_prod]
    exact Nat.pow_le_pow_right hH (Nat.mul_le_mul hd hd')
  · intro j
    rw [hr, Finset.mul_sum, Nat.cast_mul]
    apply Whole.sum
    intro i _
    convert (hx i).mul (array_whole a (i,j)) using 1
    dsimp only [a]
    ring

end
end Chowla.Transport
end
end

-- Chowla.Transport.Choices
/-! # Finite lists of nearby rational vectors

The rational vectors have no bound on their numerators. Center each
coordinate at the nearest integer multiple of the prescribed global
coefficient before counting possibilities. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

def width (Q : ℕ) (E : ℝ) : ℕ := ⌈(Q:ℝ)*E + 1⌉₊
def choicesCost (D Q : ℕ) (E : ℝ) : ℕ := Q * (2*width Q E + 1)^D

variable {ι : Type*} [Fintype ι] {q Q : ℕ} {E : ℝ} {v x : ι → ℝ}

def options (Q q : ℕ) (E a : ℝ) : Finset ℝ :=
  let r := (width Q E : ℤ)
  let m := round ((q:ℝ)*a)
  (Icc (-r) r).image fun i : ℤ => ((↑(m+i) : ℝ) / (q:ℝ))

private theorem card_options (Q q : ℕ) (E a : ℝ) :
    (options Q q E a).card ≤ 2 * width Q E + 1 := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

private theorem mem_options {a b : ℝ} (hq : 0 < q) (hQ : q ≤ Q)
    (hb : Whole (q*b)) (he : |a-b| ≤ E) : b ∈ options Q q E a := by
  obtain ⟨z, hz⟩ := hb
  let m := round ((q:ℝ)*a)
  have ha : |(q:ℝ)*a - (m:ℝ)| ≤ 1/2 := abs_sub_round _
  have he' : |(q:ℝ)*a - (z:ℝ)| ≤ Q*E := by
    rw [hz, ← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul (Nat.cast_le.mpr hQ) he (abs_nonneg _) (Nat.cast_nonneg _)
  have hdiff : |(↑(z-m) : ℝ)| ≤ (width Q E : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Int.cast_sub, abs_le]
    rw [abs_le] at ha he'
    constructor <;> linarith
  have hi : |z-m| ≤ (width Q E : ℤ) := by exact_mod_cast hdiff
  refine mem_image.mpr ⟨z-m, mem_Icc.mpr (abs_le.mp hi), ?_⟩
  change (↑(m+(z-m)) : ℝ) / q = b
  rw [add_sub_cancel, hz, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]

def choices (Q : ℕ) (E : ℝ) (v : ι → ℝ) : Finset (ι → ℝ) := by
  classical
  exact (Icc 1 Q).biUnion (fun q => Fintype.piFinset fun i => options Q q E (v i))

theorem card_choices (Q : ℕ) (E : ℝ) (v : ι → ℝ) :
    (choices Q E v).card ≤ choicesCost (Fintype.card ι) Q E := by
  classical
  unfold choices
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, (2 * width Q E + 1)^Fintype.card ι := by
      refine sum_le_sum fun q _ => ?_
      rw [Fintype.card_piFinset]
      simpa only [prod_const, card_univ] using
        (prod_le_prod (s := univ) fun i _ => card_options Q q E (v i))
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; rfl

theorem mem_choices (hq : 0 < q) (hQ : q ≤ Q)
    (hx : OnGrid q x) (he : ∀ i, |v i-x i| ≤ E) : x ∈ choices Q E v := by
  classical
  unfold choices
  exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq,hQ⟩,
    Fintype.mem_piFinset.mpr fun i => mem_options hq hQ (hx i) (he i)⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Exceptions
/-! # Uniform prime tests at all positive degrees and multipliers -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {P T U J M : ℕ} {Q H : ℝ}

theorem tests_outside (v : ι → ℝ) (hd : ∀ i, d i ≤ J)
    (hrec : ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T U)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U*Q ≤ H) :
    ∃ E ⊆ primes P, T*E.card ≤ Fintype.card ι * M * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Tests d P U p M Q H v := by
  let I := (univ.filter fun i => 0 < d i) ×ˢ Icc 1 M
  let j (x : ι × ℕ) := d x.1
  let α (x : ι × ℕ) := x.2 * v x.1
  have hj (x) (hx : x ∈ I) : 0 < j x ∧ j x ≤ J :=
    ⟨(mem_filter.mp (mem_product.mp hx).1).2, hd x.1⟩
  obtain ⟨E, hE, hc, h⟩ := recurrence_dilated I j α hrec hj hH hQ hu
  refine ⟨E, hE, hc.trans (Nat.mul_le_mul_right _ ?_), ?_⟩
  · unfold I
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  intro p hp he i hi m hm hm'
  exact h p hp he (i,m) (mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hi⟩, mem_Icc.mpr ⟨hm,hm'⟩⟩)

end Chowla.Transport
end
end

-- Chowla.Transport.Factor
/-! # Finite transport down a subgroup chain

A pair of left and right factors (A,R) leaves A⁻¹gR⁻¹ as its
remainder. Factoring the remainder by (B,C) gives the pair
(AB,CR). Each stage fixes its list before seeing the prime, residue
or local factors. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law

variable {G : Type*} [Group G]

abbrev Action (G : Type*) [Group G] := ∀ p : ℕ, Fin p → G →* G
abbrev Bound (G : Type*) := G → G → Prop

def comp (z w : G × G) : G × G := (z.1 * w.1, w.2 * z.2)
def rem (g : G) (z : G × G) : G := z.1⁻¹ * g * z.2⁻¹

def residual (l : G →* G) (z : G × G) (a r : G) : G × G :=
  ((l z.1)⁻¹ * a, r * (l z.2)⁻¹)

/-- Intermediate form. The row condition and the global remainder
must both land in the next subgroup, with updated local bounds. -/
def Step (L : Action G) (B U V : Subgroup G) (loc loc' out : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g ∈ U, ∃ E ⊆ primes P, T*E.card ≤ c*(primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ V) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a ∈ U, ∀ r ∈ U, loc a r →
        rem (L p b g) (a,r) ∈ B → ∃ z ∈ S,
          let t := residual (L p b) z a r
          t.1 ∈ V ∧ t.2 ∈ V ∧ loc' t.1 t.2

/-- The global pair is selected from a fixed list. Only its position
in the list is allowed to depend on the local factorization. -/
def Factor (L : Action G) (B U : Subgroup G) (loc out : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g ∈ U, ∃ E ⊆ primes P, T*E.card ≤ c*(primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ B) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a ∈ U, ∀ r ∈ U, loc a r →
        rem (L p b g) (a,r) ∈ B → ∃ z ∈ S,
          a⁻¹ * L p b z.1 ∈ B ∧ r * (L p b z.2)⁻¹ ∈ B

variable {L : Action G} {B U V : Subgroup G} {loc loc' out out' finalBound : Bound G}
  {P T c c' m m' : ℕ}

theorem rem_comp (g : G) (z w : G × G) : rem g (comp z w) = rem (rem g z) w := by
  simp only [rem, comp, mul_inv_rev]
  group

theorem rem_residual (l : G →* G) (g : G) (z : G × G) (a r : G) :
    rem (l (rem g z)) (residual l z a r) = rem (l g) (a,r) := by
  simp only [rem, residual, map_mul, map_inv]
  group

theorem Factor.terminal (L : Action G) (B : Subgroup G) (loc : Bound G)
    (P T : ℕ) (h : out 1 1) : Factor L B B loc out P T 0 1 := by
  refine fun g hg => ⟨∅, empty_subset _, by simp, {(1,1)}, by simp, ?_, ?_⟩
  · simp [h, rem, hg]
  · intro p hp he b a ha r hr _ _
    exact ⟨(1,1), mem_singleton_self _, by simp [B.inv_mem ha], by simp [hr]⟩

theorem Step.compose (h : Step L B U V loc loc' out P T c m)
    (h' : Factor L B V loc' out' P T c' m')
    (hcomp : ∀ A R A' R' : G, out A R → out' A' R' → finalBound (A*A') (R'*R)) :
    Factor L B U loc finalBound P T (c+m*c') (m*m') := by
  classical
  intro g hg
  obtain ⟨E,hE,he,S,hs,hglobal,hlocal⟩ := h g hg
  choose! F hf hfc W hw hglob hloc using fun z hz => h' (rem g z) (hglobal z hz).2
  let E' := E ∪ S.biUnion F
  let S' := S.biUnion (fun z => (W z).image (comp z))
  refine ⟨E', ?_, ?_, S', ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hE hp
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
    exact hf z hz hp
  · calc
      _ ≤ T * (E.card + ∑ z ∈ S, (F z).card) := Nat.mul_le_mul_left _
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      _ = T * E.card + ∑ z ∈ S, T*(F z).card := by rw [mul_add, mul_sum]
      _ ≤ c * (primes P).card + ∑ _z ∈ S, c' * (primes P).card :=
        (add_le_add) he (sum_le_sum hfc)
      _ = (c+S.card*c') * (primes P).card := by
        rw [sum_const, smul_eq_mul]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _z ∈ S, m' := sum_le_sum fun z hz => card_image_le.trans (hw z hz)
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs
  · intro w hw
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
    obtain ⟨z',hz',rfl⟩ := mem_image.mp hw
    rw [rem_comp]
    exact ⟨hcomp _ _ _ _ (hglobal z hz).1 (hglob z hz z' hz').1, (hglob z hz z' hz').2⟩
  intro p hp hgood b a ha r hr hl hrem
  have he' : p ∉ E := fun he => hgood (mem_union_left _ he)
  obtain ⟨z,hz,ha',hr',ht⟩ := hlocal p hp he' b a ha r hr hl hrem
  have hf' : p ∉ F z := fun he => hgood (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,he⟩))
  obtain ⟨w,hw,hw₁,hw₂⟩ := hloc z hz p hp hf' b _ ha' _ hr' ht
    (by rw [rem_residual]; exact hrem)
  refine ⟨comp z w, mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hw⟩, ?_, ?_⟩
  · simpa only [comp, residual, map_mul, mul_inv_rev, inv_inv, mul_assoc] using hw₁
  · simpa only [comp, residual, map_mul, mul_inv_rev, inv_inv, mul_assoc] using hw₂

end Chowla.Transport
end
end

-- Chowla.Transport.Controlled
/-! # Final factorization with bounds on the residual pair -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law

variable {G : Type*} [Group G] {L : Action G} {B : Subgroup G}
  {loc out residueBound : Bound G} {P T c m : ℕ}

def Controlled (L : Action G) (B : Subgroup G) (loc out residueBound : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g : G, ∃ E ⊆ primes P, T*E.card ≤ c*(primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ B) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a r : G, loc a r →
        rem (L p b g) (a,r) ∈ B → ∃ z ∈ S,
          a⁻¹ * L p b z.1 ∈ B ∧ r * (L p b z.2)⁻¹ ∈ B ∧
          residueBound (a⁻¹ * L p b z.1) (r * (L p b z.2)⁻¹)

theorem Factor.controlled (h : Factor L B ⊤ loc out P T c m)
    (hb : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r A R : G, loc a r → out A R →
      residueBound (a⁻¹ * L p b A) (r * (L p b R)⁻¹)) :
    Controlled L B loc out residueBound P T c m := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g (Subgroup.mem_top _)
  refine ⟨E,hE,he,S,hS,hs,?_⟩
  intro p hp he b a r ha hr
  obtain ⟨z,hz,hl,hrr⟩ := hrow p hp he b a (Subgroup.mem_top _) r (Subgroup.mem_top _) ha hr
  exact ⟨z,hz,hl,hrr,hb p hp b a r _ _ ha (hs z hz).1⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Layer
/-! # Coordinates of a single abelian quotient

The rational section need only split the linear coordinate map.
It is never required to be a group homomorphism. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {G ι : Type*} [Group G]

/-- A quotient chart on a pair of subgroups of the trajectory group. -/
structure Layer (U V : Subgroup G) (ι : Type*) where
  proj : G → ι → ℝ
  lift : (ι → ℝ) → G
  mul : ∀ g ∈ U, ∀ h ∈ U, proj (g*h) = proj g + proj h
  kernel : ∀ g ∈ U, proj g = 0 ↔ g ∈ V
  mem : ∀ x, lift x ∈ U
  split : ∀ x, proj (lift x) = x

variable {B U V : Subgroup G} {L : Action G} {p : ℕ}

namespace Layer

variable (A : Layer U V ι)

lemma one : A.proj 1 = 0 := (A.kernel 1 U.one_mem).mpr V.one_mem

lemma inv {g : G} (hg : g ∈ U) : A.proj g⁻¹ = -A.proj g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← A.mul _ (U.inv_mem hg) _ hg, inv_mul_cancel, A.one]

lemma rem_mem {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    rem g (a,r) ∈ U :=
  U.mul_mem (U.mul_mem (U.inv_mem ha) hg) (U.inv_mem hr)

lemma proj_rem {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    A.proj (rem g (a,r)) = -A.proj a + A.proj g + -A.proj r := by
  rw [show rem g (a,r) = a⁻¹ * g * r⁻¹ from rfl, A.mul _ (U.mul_mem (U.inv_mem ha) hg)
    _ (U.inv_mem hr), A.mul _ (U.inv_mem ha) _ hg, A.inv ha, A.inv hr]

lemma rem_iff {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    rem g (a,r) ∈ V ↔ A.proj g = A.proj a + A.proj r := by
  rw [← A.kernel _ (rem_mem ha hg hr), A.proj_rem ha hg hr]
  constructor
  · intro h
    have h' := congrArg (fun x => A.proj a + x + A.proj r) h
    simpa only [add_zero] using (show A.proj g = A.proj a + 0 + A.proj r from
      Eq.trans (by abel) h')
  · intro h
    rw [h]
    abel

def candidates (g : G) (r : ι → ℝ) : G × G := (A.lift (A.proj g - r), A.lift r)

lemma candidate_mem {g : G} (hg : g ∈ U) (r : ι → ℝ) :
    rem g (A.candidates g r) ∈ V := by
  rw [candidates, A.rem_iff (A.mem _) hg (A.mem _), A.split, A.split, sub_add_cancel]

/-- The local residue lies in the next subgroup as soon as the two
new factors have precisely the prescribed projection. -/
lemma residue {l : G →* G} {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hU : ∀ g ∈ U, l g ∈ U) (hl : ∀ g ∈ U, A.proj (l g) = f (A.proj g))
    {x y : ι → ℝ} {a r : G}
    (ha : a ∈ U) (hr : r ∈ U) (hx : f x = A.proj a) (hy : f y = A.proj r) :
    (l (A.lift x))⁻¹ * a ∈ V ∧ r * (l (A.lift y))⁻¹ ∈ V := by
  have hsx := hU _ (A.mem x)
  have hsy := hU _ (A.mem y)
  constructor
  · rw [← A.kernel _ (U.mul_mem (U.inv_mem hsx) ha), A.mul _ (U.inv_mem hsx) _ ha,
      A.inv hsx, hl _ (A.mem x), A.split, hx, neg_add_cancel]
  · rw [← A.kernel _ (U.mul_mem hr (U.inv_mem hsy)), A.mul _ hr _ (U.inv_mem hsy),
      A.inv hsy, hl _ (A.mem y), A.split, hy, add_neg_cancel]

end Layer

end Chowla.Transport
end
end

-- Chowla.Minimax.Separation
/-! # Sparse separation by projected updates

Every failed approximation supplies one new witness. After m updates,
comparison with any fixed global word gives a regret bound with initial
cost one. Taking m at least 4/τ² gives a uniform separating margin τ/2.
This produces an actual finite mixture in the original witness class.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row

variable {N m : ℕ} {W : Waves} {C : Block N} {T : Set (Block N)} {τ : ℝ}

def blend (f : Fin m → Block N) : Block N :=
  fun n => cav (uniformLaw _) fun i => f i n

theorem blend_bound (hm : 0 < m) {f : Fin m → Block N}
    (hf : ∀ i n, ‖f i n‖ ≤ 1) (n : Fin N) : ‖blend f n‖ ≤ 1 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i => hf i n

theorem blend_pair (f : Fin m → Block N) (x : Block N) :
    (pair x (blend f)).re = (∑ i, (pair x (f i)).re) / m := by
  unfold blend
  rw [pair_cav_right x (uniformLaw _) f]
  simp only [cav, uniformLaw, Fintype.card_fin, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_sum]
  rw [div_eq_inv_mul]

private theorem update (C : Block N) {w : Block N} {c a : Word}
    (hw : energy w ≤ 1) (he : τ ≤ (pair (C-front N c) w).re) {s : ℝ} (hs : 0 < s) :
    energy (front N c + s • w - front N a) +
      2*s*(τ - (pair (C-front N a) w).re) ≤ energy (front N c - front N a) + s^2 := by
  rw [add_sub_right_comm, energy_step]
  have h := mul_le_mul_of_nonneg_left he hs.le
  simp only [pair_sub, Complex.sub_re] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hw (sq_nonneg s)]

private theorem accumulate (hN : 0 < N)
    (hT : ∀ w ∈ T, ∀ n, ‖w n‖ ≤ 1)
    (hsep : ∀ c ∈ W.hull, ∃ w ∈ T, τ ≤ (pair (C-front N c) w).re)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ (f : Fin m → Block N) (c : Word), (∀ i, f i ∈ T) ∧ c ∈ W.hull ∧
      ∀ a ∈ W.hull,
        energy (front N c - front N a) +
          2*s*(m*τ - ∑ i, (pair (C-front N a) (f i)).re) ≤ 1 + m*s^2 := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, 0, fun i => Fin.elim0 i, W.hull_zero, ?_⟩
    intro a ha
    have h : front N (0 : Word) = 0 := rfl
    rw [energy_comm, h, sub_zero]
    simpa using (energy_bound hN (x := front N a) fun i => Waves.hull_bound ha i.val)
  | succ m ih =>
    obtain ⟨f,c,hf,hc,hreg⟩ := ih
    obtain ⟨w,hw,he⟩ := hsep c hc
    obtain ⟨c',hc',hproj⟩ := project W (front N c + s • w)
    refine ⟨Fin.cons (α := fun _ => Block N) w f, c', ?_, hc', ?_⟩
    · intro i
      exact Fin.cases hw hf i
    intro a ha
    have h := update C (a := a) (energy_bound hN (hT w hw)) he hs
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    linarith only [hreg a ha, hproj a ha, h]

/-- A uniform mixture of m original witnesses, repeated witnesses allowed. -/
theorem separate (hN : 0 < N) (hτ : 0 < τ) (hm : 4 ≤ (m:ℝ) * τ^2)
    (hT : ∀ w ∈ T, ∀ n, ‖w n‖ ≤ 1)
    (hsep : ∀ c ∈ W.hull, ∃ w ∈ T, τ ≤ (pair (C-front N c) w).re) :
    ∃ f : Fin m → Block N, (∀ i, f i ∈ T) ∧
      ∀ a ∈ W.hull, τ/2 ≤ (pair (C-front N a) (blend f)).re := by
  have hm' : (0 : ℝ) < m := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm)
    (sq_nonneg _)
  obtain ⟨f,c,hf,_,hr⟩ := accumulate hN hT hsep (show 0 < τ/2 by positivity) m
  refine ⟨f,hf,?_⟩
  intro a ha
  rw [blend_pair, le_div_iff₀ hm']
  apply le_of_mul_le_mul_left _ hτ
  linarith only [hr a ha, hm, energy_nonneg (front N c - front N a)]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Witness
/-! # A witness for a failed hull approximation

The local rows and the restrictions of any global competitor are in the
same hull. Thus half their difference is again a cost-one mixture. Testing
this mixture against itself uses precisely the threshold η²/4, without
an approximation to the closed hull.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N : ℕ} {P : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ : ℝ}

def mixture (w : P → ℝ) (v : ∀ _ : P, Block N) : Block N :=
  fun n => cav w (fun p => v p n)

/-- The required special case of detection for arbitrary bounded input words. -/
def Witness (W : Waves) (P : Finset ℕ) (N : ℕ) (w : P → ℝ)
    (T : Set (Block N)) (η τ : ℝ) : Prop :=
  ∀ v : ∀ _ : P, Block N, LocalRows W P N 1 v → ∀ B : Block N, (∀ i, ‖B i‖ ≤ 1) →
    η^2 / 4 ≤ ‖pair B (mixture w v)‖ → ∃ f ∈ T, τ ≤ ‖pair B f‖

def rotations (T : Set (Block N)) : Set (Block N) :=
  {g | ∃ f ∈ T, ∃ z : ℂ, ‖z‖ = 1 ∧ g = z • f}

theorem rotations_bound (hT : ∀ f ∈ T, ∀ i, ‖f i‖ ≤ 1) :
    ∀ f ∈ rotations T, ∀ i, ‖f i‖ ≤ 1 := by
  rintro _ ⟨f,hf,z,hz,rfl⟩ i
  rw [Pi.smul_apply, norm_smul, hz, one_mul]
  exact hT f hf i

theorem pair_smul_left (x y : Block N) (r : ℝ) :
    pair (r • x) y = (r : ℂ) * pair x y := by
  simp only [pair, Pi.smul_apply, Complex.real_smul, mul_assoc, mul_cav]

theorem pair_smul_right (x y : Block N) (z : ℂ) :
    pair x (z • y) = pair x y * conj z := by
  unfold pair
  rw [← cav_mul]
  exact cav_congr fun i => by rw [Pi.smul_apply, smul_eq_mul, map_mul]; ring

private theorem rotate {x f : Block N} (hf : f ∈ T) (hτ : 0 < τ)
    (h : τ ≤ ‖pair ((1/2:ℝ) • x) f‖) :
    ∃ g ∈ rotations T, τ ≤ (pair x g).re := by
  rw [pair_smul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  let z := pair x f
  have hz : 0 < ‖z‖ := by unfold z; linarith
  let c := z / (‖z‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_self hz.ne']
  refine ⟨c • f, ⟨f,hf,c,hc,rfl⟩, ?_⟩
  rw [pair_smul_right]
  have he : z * conj c = (‖z‖ : ℂ) := by
    unfold c
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
  change τ ≤ (z * conj c).re
  rw [he, Complex.ofReal_re]
  change τ ≤ 1/2 * ‖z‖ at h
  linarith

theorem unit_rows (hp : ∀ p ∈ P, 0 < p) (hv : LocalRows W P N 1 v) (p : P) (i : Fin N) :
    ‖v p i‖ ≤ 1 := by
  obtain ⟨a,ha,he⟩ := hv p ⟨i.val % p.val, Nat.mod_lt _ (hp p p.property)⟩
  rw [he i rfl]
  exact ha.bound zero_le_one _

theorem unit_mixture (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hv : LocalRows W P N 1 v) (i : Fin N) : ‖mixture w v i‖ ≤ 1 :=
  norm_cav_le hw hw1 fun p => unit_rows hp hv p i

def differences (v : ∀ _ : P, Block N) (a : Word) : ∀ _ : P, Block N :=
  fun p => (1/2:ℝ) • (v p - front N a)

theorem differences_local (hr : Relative W) (hp : ∀ p ∈ P, 0 < p)
    (hv : LocalRows W P N 1 v) {a : Word} (ha : a ∈ W.hull) :
    LocalRows W P N 1 (differences v a) := by
  intro p b
  obtain ⟨c,⟨x,hx,rfl⟩,he⟩ := hv p b
  have hb : read b.val a ∈ W.hull :=
    Waves.hull_map (read b.val) (continuous_pi fun n => continuous_apply (b.val + n))
      (by intros; rfl) (fun _ => hr.read_mem _) ha
  let y := dilate p.val (read b.val a)
  have hy : y ∈ W.hull := Waves.hull_dilate hb (hp p p.property)
  let z := (1/2:ℝ) • x + (1/2:ℝ) • (-y)
  have hz : z ∈ W.hull :=
    convex_closedConvexHull hx (Waves.hull_neg hy) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨z, ⟨z,hz,(one_smul ℝ _).symm⟩, ?_⟩
  intro n hn
  have hny : y (n.val / p.val) = a n.val := by
    unfold y dilate Raise.read
    rw [← hn, Nat.mod_add_div]
  simp only [differences, z, front, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    he n hn, one_smul, hny, smul_add, smul_neg, sub_eq_add_neg]

theorem mixture_differences (hw1 : ∑ p, w p = 1) (v : ∀ _ : P, Block N) (a : Word) :
    mixture w (differences v a) = (1/2:ℝ) • (mixture w v - front N a) := by
  funext n
  simp only [mixture, differences, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
    mul_cav, cav_sub, cav_const hw1]

theorem Witness.residual (h : Witness W P N w T η τ)
    (hr : Relative W) (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hτ : 0 < τ) (hv : LocalRows W P N 1 v) {a : Word} (ha : a ∈ W.hull)
    (he : η^2 < energy (front N a - mixture w v)) :
    ∃ g ∈ rotations T, τ ≤ (pair (mixture w v - front N a) g).re := by
  have hu := differences_local hr hp hv ha
  let B := mixture w (differences v a)
  have hB : ∀ i, ‖B i‖ ≤ 1 := unit_mixture hp hw hw1 hu
  have he' : η^2 / 4 ≤ ‖pair B B‖ := by
    rw [pair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _)]
    unfold B
    rw [mixture_differences hw1, energy_smul, energy_comm]
    linarith only [he]
  obtain ⟨f,hf,hf'⟩ := h _ hu B hB he'
  unfold B at hf'
  rw [mixture_differences hw1] at hf'
  exact rotate hf hτ hf'

end Chowla.Minimax
end
end

-- Chowla.Minimax.High
/-! # Quantitative input from the high-order extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Extract

/-- An arbitrary cost-one pairing of squared signal η²/4 forces Gowers uniformity
norm at least ρ on its first input. -/
def High (W : IntegerWaves) (P : Finset ℕ) (N : ℕ) (w : P → ℝ)
    (k : ℕ) (η ρ : ℝ) : Prop :=
  ∀ v : ∀ _ : P, Block N, LocalRows W.toWaves P N 1 v →
    ∀ B : Block N, (∀ i, ‖B i‖ ≤ 1) →
      η^2 / 4 ≤ ‖pair B (mixture w v)‖ →
        ρ ≤ finiteSupportGowersNorm k (window N) (padWord B)

variable {N k : ℕ} {W : IntegerWaves} {P : Finset ℕ} {w : P → ℝ} {η ρ τ : ℝ}

/-- Restrict the global tests to the finite block under consideration. -/
def tests (N : ℕ) (Good : (ℤ → ℂ) → Prop) : Set (Block N) :=
  {g | ∃ U, Good U ∧ g = fun i : Fin N => U i.val}

theorem tests_bound {Good : (ℤ → ℂ) → Prop}
    (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1) :
    ∀ x ∈ tests N Good, ∀ i, ‖x i‖ ≤ 1 := by
  rintro x ⟨U,hU,rfl⟩ i
  exact hG _ hU _

theorem High.witness {Good : (ℤ → ℂ) → Prop} (h : High W P N w k η ρ)
    (hinv : ∀ f : ℤ → ℂ, (∀ x ∈ window N, ‖f x‖ ≤ 1) →
      ρ ≤ finiteSupportGowersNorm k (window N) f →
        ∃ U, Good U ∧ τ ≤ ‖finiteCorrelation (window N) f U‖) :
    Witness W.toWaves P N w (tests N Good) η τ := by
  intro v hv B hB hcorr
  obtain ⟨U,hU,hu⟩ := hinv _ (fun x _ => padWord_bound hB x) (h _ hv B hB hcorr)
  exact ⟨_,⟨U,hU,rfl⟩, by rwa [padWord_pair] at hu⟩

end Chowla.Minimax
end
end

-- Chowla.Minimax.Residues
/-! # Exact disintegration into prime lines

The lengths here are those of the actual lines in the half-open interval.
This avoids an endpoint error when the prime does not divide the length.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N p : ℕ} {P : Finset ℕ}

def pad (x : Block N) : Word := fun n => if hn : n < N then x ⟨n,hn⟩ else 0

@[simp] theorem pad_apply (x : Block N) (i : Fin N) : pad x i.val = x i := by
  simp [pad]

def length (N : ℕ) (b : Fin p) : ℕ := (N + (p-b.val-1)) / p

lemma lt_length {b : Fin p} {i : ℕ} : i < length N b ↔ b.val + p * i < N := by
  have hp : 0 < p := Nat.zero_lt_of_lt b.isLt
  rw [length, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp, Nat.succ_mul, mul_comm i]
  omega

lemma length_pos (h : p ≤ N) (b : Fin p) : 0 < length N b := by
  rw [lt_length, mul_zero, add_zero]
  exact b.isLt.trans_le h

def mass (N : ℕ) (b : Fin p) : ℝ := length N b / (N:ℝ)

theorem mass_nonneg (N : ℕ) (b : Fin p) : 0 ≤ mass N b := by
  unfold mass
  positivity

theorem mass_le (hp : p ≤ N) (b : Fin p) : mass N b ≤ 2 / (p:ℝ) := by
  have hp' : 0 < p := Nat.zero_lt_of_lt b.isLt
  have hN : 0 < N := hp'.trans_le hp
  rw [mass, div_le_div_iff₀ (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hp')]
  have h : length N b * p ≤ 2 * N :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  exact_mod_cast h

theorem sum_residues (hp : 0 < p) (N : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ range N, F n = ∑ b : Fin p, ∑ i ∈ range (length N b), F (b.val+p*i) := by
  let r (u : (_b : Fin p) × ℕ) := u.1.val + p*u.2
  rw [← sum_sigma univ (fun b : Fin p => range (length N b)) (fun u => F (r u))]
  refine sum_nbij' (fun n => ⟨⟨n % p,Nat.mod_lt n hp⟩,n/p⟩) r ?_ ?_ ?_ ?_ ?_
  · intro n hn
    refine mem_sigma.mpr ⟨mem_univ _,mem_range.mpr (lt_length.mpr ?_)⟩
    change n % p + p*(n/p) < N
    rwa [Nat.mod_add_div, ← mem_range]
  · rintro ⟨b,i⟩ h
    exact mem_range.mpr (lt_length.mp (mem_range.mp (mem_sigma.mp h).2))
  · intro n _
    exact Nat.mod_add_div _ _
  · rintro ⟨b,i⟩ _
    have h₁ : (b.val+p*i) % p = b.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have h₂ : (b.val+p*i)/p = i := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add]
    exact Sigma.ext (Fin.ext h₁) (heq_of_eq h₂)
  · intro n _
    change F n = F (n % p + p*(n/p))
    rw [Nat.mod_add_div]

theorem sum_mass (hp : 0 < p) (hN : 0 < N) : ∑ b : Fin p, mass N b = 1 := by
  have he := sum_residues hp N (fun _ => (1:ℝ))
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at he
  simp only [mass, ← sum_div, ← he, div_self (show (N : ℝ) ≠ 0 by positivity)]

/-- Real pairing with a global test, in the local probability normalization. -/
def line (b : Fin p) (x : Word) (g : Block N) : ℝ :=
  𝔼 i ∈ range (length N b), (x i * conj (pad g (b.val+p*i))).re

theorem line_le_one (h : p ≤ N) (b : Fin p) {x : Word} {g : Block N}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) : line b x g ≤ 1 := by
  refine expect_le (nonempty_range_iff.mpr (length_pos h b).ne') fun i hi => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, pad, dite_eq_left (lt_length.mp (mem_range.mp hi))]
  exact (mul_le_mul (hx i) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem pair_lines (hp : 0 < p) (v g : Block N) (x : Fin p → Word)
    (hx : ∀ b : Fin p, ∀ i : Fin N, i.val % p = b.val → v i = x b (i.val / p)) :
    (pair v g).re = ∑ b : Fin p, mass N b * line b (x b) g := by
  let F := fun n => (pad v n * conj (pad g n)).re
  have he : (pair v g).re = (∑ n ∈ range N, F n) / N := by
    rw [pair_re, ← Fin.sum_univ_eq_sum_range F N]
    simp only [avg, uniformLaw, Fintype.card_fin, F, pad_apply, inv_mul_eq_div, ← sum_div]
  rw [he, sum_residues hp, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [mass, line, div_mul_eq_mul_div, ← card_mul_expect, card_range]
  congr 2
  refine expect_congr rfl fun i hi => ?_
  have hi' : b.val + p*i < N := lt_length.mp (mem_range.mp hi)
  have hx' := hx b ⟨_,hi'⟩ (by
    change (b.val+p*i) % p = b.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt])
  change v ⟨_,hi'⟩ = x b ((b.val+p*i)/p) at hx'
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add] at hx'
  unfold F
  rw [pad, dite_eq_left hi', hx']

theorem mixture_re (w : P → ℝ) (v : ∀ _ : P, Block N) (g : Block N) :
    (pair (mixture w v) g).re = ∑ p, w p * (pair (v p) g).re := by
  unfold mixture
  rw [pair_cav_left w v g]
  simp only [cav, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

end Chowla.Minimax
end
end

-- Chowla.Rows.Training
/-! # Least squares on a row with many reference words -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N : ℕ} {ι β : Type*} [Fintype β]

/-- A fixed tie rule. -/
def best [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ι :=
  Classical.choose (exists_min_image univ f univ_nonempty)

theorem best_le [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ι) :
    f (best f) ≤ f a :=
  (Classical.choose_spec (exists_min_image univ f univ_nonempty)).2 _ (mem_univ a)

def objective (Ω : β → ℕ → ℝ) (n : ℕ) (Q : β → Fin N → ℝ) (a : Fin N → ℝ) : ℝ :=
  𝔼 j, distance (Ω j) n a (Q j)

theorem distance_avg (Ω : β → ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance (fun n => 𝔼 j, Ω j n) n a b = 𝔼 j, distance (Ω j) n a b := by
  unfold distance
  simp_rw [expect_mul]
  exact expect_comm _ _ _

theorem train_point {Ω : β → ℕ → ℝ} (hp : ∀ j n, 0 ≤ Ω j n)
    {n : ℕ} {Q : β → Fin N → ℝ} {a b : Fin N → ℝ}
    (h : objective Ω n Q a ≤ objective Ω n Q b) (Y : Fin N → ℝ) :
    distance (fun x => 𝔼 j, Ω j x) n a b ≤
      8 * distance (fun x => 𝔼 j, Ω j x) n b Y + 8 * objective Ω n Q Y := by
  have h₁ : distance (fun x => 𝔼 j, Ω j x) n a b ≤
      2 * objective Ω n Q a + 2 * objective Ω n Q b := by
    rw [distance_avg]
    unfold objective
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun j _ => ?_
    rw [distance_comm _ _ b (Q j)]
    exact distance_triangle (hp j) n a b (Q j)
  have h₂ : objective Ω n Q b ≤ 2 * distance (fun x => 𝔼 j, Ω j x) n b Y +
      2 * objective Ω n Q Y := by
    rw [distance_avg]
    unfold objective
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun j _ => distance_triangle (hp j) n b (Q j) Y
  linarith only [h₁, h₂, h]

variable {W : ℕ → ℝ} {Ω : β → ℕ → ℝ} {Q : β → Block N}
variable {a b Y : Block N}

theorem err_avg (u : Cut) (k : ℕ) (hb : ∀ j, Bdd fun _ n => Ω j n)
    (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j, Ω j n) a b = 𝔼 j, err u k (Ω j) a b := by
  unfold err
  simp_rw [distance_avg]
  exact I_expect u k univ
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j _ => bdd_distance (hb j) ha hc)

theorem train (u : Cut) (k : ℕ) (hb : ∀ j, Bdd fun _ n => Ω j n)
    (hp : ∀ j n, 0 ≤ Ω j n) (he : ∀ n, (𝔼 j, Ω j n) = W n)
    (ha : One a) (hc : One b) (hq : ∀ j, One (Q j)) (hy : One Y)
    (h : ∀ X n, objective Ω n (fun j => Q j X n) (a X n) ≤
      objective Ω n (fun j => Q j X n) (b X n)) :
    err u k W a b ≤ 8 * err u k W b Y + 8 * (𝔼 j, err u k (Ω j) Y (Q j)) := by
  rw [← funext he]
  have hw := bdd_expect univ (fun j _ n => Ω j n) (fun j _ => hb j)
  let O (j : β) : Obs := fun X n => distance (Ω j) n (Y X n) (Q j X n)
  have ho (j) (_ : j ∈ univ) : Bdd (O j) := bdd_distance (hb j) hy (hq j)
  have hm := bdd_expect univ O ho
  have ht := bdd_distance hw hc hy
  refine le_trans (I_mono u k (bdd_distance hw ha hc)
    (((bdd_const 8).mul ht).add ((bdd_const 8).mul hm)) ?_) ?_
  · exact fun X n => train_point hp (h X n) (Y X n)
  rw [I_add u k ((bdd_const 8).mul ht) ((bdd_const 8).mul hm),
    I_const_mul u k 8 ht, I_const_mul u k 8 hm, I_expect u k univ O ho]
  exact le_rfl

end Chowla.Rows
end
end

-- Chowla.Rows.MeanError
/-! # Averaging a family of weighted errors -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N : ℕ} {ι : Type*} {Ω : ι → ℕ → ℝ} {a b : Block N}

theorem err_average_over (u : Cut) (k : ℕ) (s : Finset ι)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j ∈ s, Ω j n) a b = 𝔼 j ∈ s, err u k (Ω j) a b := by
  have he (X n) : distance (fun n => 𝔼 j ∈ s, Ω j n) n (a X n) (b X n) =
      𝔼 j ∈ s, distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp_rw [expect_mul]
    exact expect_comm _ _ _
  unfold err
  simp_rw [he]
  exact I_expect u k s
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j hj => bdd_distance (hb j hj) ha hc)

theorem err_weighted (u : Cut) (k : ℕ) (s : Finset ι) (w : ι → ℝ)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => ∑ j ∈ s, w j * Ω j n) a b =
      ∑ j ∈ s, w j * err u k (Ω j) a b := by
  have he (X n) : distance (fun n => ∑ j ∈ s, w j * Ω j n) n (a X n) (b X n) =
      ∑ j ∈ s, w j * distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp only [sum_mul, mul_assoc, mul_expect]
    exact expect_sum_comm _ _ _
  unfold err
  simp_rw [he]
  rw [I_sum u k s (fun j X n => w j * distance (Ω j) n (a X n) (b X n))
    (fun j hj => (bdd_const _).mul (bdd_distance (hb j hj) ha hc))]
  exact sum_congr rfl fun j hj => I_const_mul u k _ (bdd_distance (hb j hj) ha hc)

theorem err_scale (u : Cut) (k : ℕ) (c : ℝ) {W : ℕ → ℝ}
    (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k (fun n => c * W n) a b = c * err u k W a b := by
  unfold err distance
  simp only [mul_assoc, ← mul_expect]
  exact I_const_mul u k c (bdd_distance hw ha hb)

end Chowla.Rows
end
end

-- Chowla.Rows.Quotient
/-! # Comparison of a marked upper block with a divided lower block -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N H e k l : ℕ}

/-- The lower starting point of a row. -/
def origin (e n : ℕ) := (n+(e-1))/e

theorem dvd_at_remainder (e n v : ℕ) : e ∣ n + v ↔ e ∣ n + (v % e) := by
  have he : n + v = n + (v % e) + e*(v/e) := by rw [add_assoc, Nat.mod_add_div]
  rw [he]
  exact Nat.dvd_add_left (dvd_mul_right _ _)

theorem origin_eq {n r : ℕ} (hr : r < e) (hd : e ∣ n + r) :
    origin e n = (n+r)/e := by
  unfold origin
  apply Nat.div_eq_of_lt_le
  · rw [Nat.div_mul_cancel hd]
    omega
  rw [add_mul, Nat.div_mul_cancel hd, one_mul]
  omega

theorem hit_identity (he : 0 < e) {n v : ℕ} (hd : e ∣ n + v) :
    n + v = e * (origin e n + v/e) := by
  have h := (dvd_at_remainder _ _ _).mp hd
  rw [origin_eq (Nat.mod_lt _ he) h, mul_add, Nat.mul_div_cancel' h, add_assoc, Nat.mod_add_div]

theorem sum_quotient (he : 0 < e) (hn : N ≤ e*H) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    ∑ i : Fin N, F (index he hn i) ≤ (e:ℝ) * ∑ j : Fin H, F j := by
  let ι (i : Fin N) : Fin e × Fin H := (⟨i.val % e,Nat.mod_lt _ he⟩, index he hn i)
  have hi : Function.Injective ι := by
    intro i j hij
    have ha : i.val % e = j.val % e := congrArg (fun x => x.1.val) hij
    have hb : i.val/e = j.val/e := congrArg (fun x => x.2.val) hij
    exact Fin.ext ((Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div]))
  calc
    _ = ∑ t ∈ univ.image ι, F t.2 := (sum_image hi.injOn).symm
    _ ≤ ∑ t : Fin e × Fin H, F t.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hF _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul]

theorem expect_quotient (he : 0 < e) (hn : N ≤ e*H) (hN : 0 < N) (hH : 0 < H)
    (hl : e*H ≤ 3*N) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (𝔼 i : Fin N, F (index he hn i)) ≤ 3 * 𝔼 j : Fin H, F j := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (sum_quotient he hn F hF) (Nat.cast_nonneg N : (0:ℝ) ≤ N)).trans ?_
  have he' : (e:ℝ) * H ≤ 3 * N := by exact_mod_cast hl
  have hs : 0 ≤ ∑ i, F i := sum_nonneg (fun _ _ => hF _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he' hs]

theorem slice_bound (u : Cut) (he : 0 < e) (hkl : k ≤ e*l) (v : ℕ) {F : Obs}
    (hf : Bdd F) (hp : ∀ X n, 0 ≤ F X n) :
    I u k (fun X n => Erase.mark e (n+v) * F X (origin e n)) ≤ (e:ℝ) * I u l F := by
  let G : Obs := fun X n => if e ∣ n then F X (n/e) else 0
  have hg : Bdd G := Swap.bdd_guard_dvd e (hf.comp (· / e))
  have h0 (X n) : 0 ≤ G X n := by unfold G; split <;> simp [hp]
  have heq (X n) : Erase.mark e (n+v) * F X (origin e n) = (e:ℝ) * G X (n+v % e) := by
    by_cases h : e ∣ n+v
    · have hd := (dvd_at_remainder _ _ _).mp h
      simp only [Erase.mark, G, h, hd, ite_true, origin_eq (Nat.mod_lt _ he) hd]
    have hd := mt (dvd_at_remainder e n v).mpr h
    simp [Erase.mark, G, h, hd]
  simp_rw [heq]
  rw [I_const_mul u k _ (hg.comp (· + v % e)), I_shift u k hg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (I_prefix u hkl hg h0).trans_eq (I_slice u l F he)

def pull (he : 0 < e) (hn : N ≤ e*H) (a : Block H) : Block N :=
  fun X n v => L e * a X (origin e n) (index he hn v)

theorem one_pull (he : 0 < e) (hn : N ≤ e*H) {a : Block H} (ha : One a) :
    One (pull he hn a) := by
  intro X n i
  rw [pull, abs_mul, abs_L_eq he, one_mul]
  exact ha _ _ _

def divided (H e : ℕ) (Y : Obs) : Block H :=
  fun X n i => L e * Y X (e*(n+i.val))

theorem one_divided (H : ℕ) (he : 0 < e) {Y : Obs} (hy : UnitBound Y) :
    One (divided H e Y) := by
  intro X n i
  rw [divided, abs_mul, abs_L_eq he, one_mul]
  exact hy _ _

end Chowla.Rows
end
end
