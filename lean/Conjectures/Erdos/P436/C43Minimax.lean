import Mathlib
import Conjectures.Erdos.P436.C38MarkedArithmetic
import Conjectures.Erdos.P436.C42Transport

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

-- Chowla.Minimax.Support
/-! # Passing a comparison from atoms to closed mixtures -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N p : ℕ} {W : Waves} {g : Block N} {A : ℝ}

/-- The maximum exists even when the supremum over individual waves is not attained. -/
theorem support (W : Waves) (g : Block N) :
    ∃ a ∈ W.hull, 0 ≤ (pair (front N a) g).re ∧
      ∀ x ∈ W.atoms, (pair (front N x) g).re ≤ (pair (front N a) g).re := by
  let F : Word → ℝ := fun a => (pair (front N a) g).re
  have hc : Continuous F := by
    simp only [F, pair_re, avg, front]
    refine continuous_finsetSum _ fun i _ => ?_
    fun_prop
  obtain ⟨a,ha,hmax⟩ := (compact_hull W).exists_isMaxOn ⟨_,W.hull_zero⟩ hc.continuousOn
  refine ⟨a,ha,?_,fun _ hx => hmax (Waves.mem_hull hx)⟩
  have he : F 0 = 0 := by simp [F, pair, front, cav]
  exact he.symm.trans_le (hmax W.hull_zero)

theorem line_continuous (b : Fin p) (g : Block N) : Continuous fun x => line b x g := by
  simp only [line, expect_eq_sum_div_card]
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  exact Complex.continuous_re.comp ((continuous_apply i).mul continuous_const)

theorem line_linear (b : Fin p) (g : Block N) (x y : Word) (s t : ℝ) :
    line b (s • x + t • y) g = s * line b x g + t * line b y g := by
  unfold line
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, add_mul, mul_assoc,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem line_hull {b : Fin p} (h : ∀ x ∈ W.atoms, line b x g ≤ A)
    {x : Word} (hx : x ∈ W.hull) : line b x g ≤ A := by
  let C := {x : Word | line b x g ≤ A}
  have hc : IsClosed C := isClosed_le (line_continuous b g) continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy s t hs ht hst
    change line b x g ≤ A at hx
    change line b y g ≤ A at hy
    change line b (s • x + t • y) g ≤ A
    rw [line_linear]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)).trans_eq
      (by rw [← add_mul, hst, one_mul])
  exact closedConvexHull_min (show W.atoms ⊆ C from fun _ => h _) hv hc hx

/-- The local comparison with any global upper bound on the atomic pairings. -/
def Compare (W : Waves) (b : Fin p) (g : Block N) (ε : ℝ) : Prop :=
  ∀ A : ℝ, (∀ x ∈ W.atoms, (pair (front N x) g).re ≤ A) →
    ∀ x ∈ W.atoms, line b x g ≤ A + ε

theorem Compare.mono {b : Fin p} {ε ε' : ℝ} (h : Compare W b g ε) (he : ε ≤ ε') :
    Compare W b g ε' :=
  fun A hA x hx => (h A hA x hx).trans (add_le_add_right he _)

/-- Local control for a fixed prime, including every exceptional residue in full. -/
theorem pair_prime (hp : 0 < p) (hpN : p ≤ N) {v : Block N} {ε : ℝ}
    (hv : ∀ b : Fin p, ∃ x : Word, W.Scaled 1 x ∧
      ∀ i : Fin N, i.val % p = b.val → v i = x (i.val / p))
    (hg : ∀ i, ‖g i‖ ≤ 1) (hA : ∀ x ∈ W.atoms, (pair (front N x) g).re ≤ A)
    (hε : 0 ≤ A + ε) (E : Finset (Fin p))
    (he : ∀ b, b ∉ E → Compare W b g ε) :
    (pair v g).re ≤ A + ε + ∑ b ∈ E, mass N b := by
  choose x hx hxr using hv
  have hx' (b : Fin p) : x b ∈ W.hull := by
    obtain ⟨a,ha,he⟩ := hx b
    rwa [he,one_smul]
  rw [pair_lines hp v g x hxr]
  calc
    _ ≤ ∑ b : Fin p, (mass N b * (A + ε) + if b ∈ E then mass N b else 0) := by
      refine sum_le_sum fun b _ => ?_
      have hm := mass_nonneg N b
      by_cases hb : b ∈ E
      · rw [ite_eq_left hb]
        have hh := line_le_one hpN b (Waves.hull_bound (hx' b)) hg
        exact (mul_le_of_le_one_right hm hh).trans (le_add_of_nonneg_left (mul_nonneg hm hε))
      · rw [ite_eq_right hb, add_zero]
        exact mul_le_mul_of_nonneg_left (line_hull (he b hb A hA) (hx' b)) hm
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_mass hp (hp.trans_le hpN), one_mul,
        sum_ite_mem, univ_inter]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Exceptions
/-! # Exception accounting for prime line comparisons

The denominator M counts all available primes, including those with
weight zero. Uniform residue probabilities are converted to actual
line lengths with a factor at most two. Taking a union over finitely
many manifolds costs the sum of the individual exceptional fractions.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N M : ℕ} {P Q : Finset ℕ} {w : P → ℝ} {D : ℝ}

abbrev Exceptions (P : Finset ℕ) := ∀ p : P, Finset (Fin p.val)

/-- Uniform primes and, conditionally on a prime, uniform residues. -/
def fraction (M : ℕ) (E : Exceptions P) : ℝ :=
  (∑ p : P, (E p).card / (p.val:ℝ)) / M

def trim (h : P ⊆ Q) (E : Exceptions Q) : Exceptions P :=
  fun p => E ⟨p.val,h p.property⟩

theorem fraction_trim (M : ℕ) (h : P ⊆ Q) (E : Exceptions Q) :
    fraction M (trim h E) ≤ fraction M E := by
  let e : P → Q := fun p => ⟨p.val,h p.property⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun p : Q => p.val) he)
  let F := fun p : Q => ((E p).card:ℝ) / p.val
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change ∑ p : P, F (e p) ≤ ∑ p : Q, F p
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => by unfold F; positivity

def union {ι : Type*} [Fintype ι] (E : ι → Exceptions P) : Exceptions P :=
  fun p => univ.biUnion fun i => E i p

theorem fraction_union {ι : Type*} [Fintype ι] (M : ℕ) (E : ι → Exceptions P) :
    fraction M (union E) ≤ ∑ i, fraction M (E i) := by
  unfold fraction
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Nat.cast_nonneg _)

/-- Weighted probability of an exceptional pair under the actual line lengths. -/
def charge (N : ℕ) (w : P → ℝ) (E : Exceptions P) : ℝ :=
  ∑ p : P, w p * ∑ b ∈ E p, mass N b

theorem charge_le (hM : 0 < M) (hpN : ∀ p ∈ P, p ≤ N)
    (hw : ∀ p, 0 ≤ w p) (hcap : ∀ p, (M:ℝ) * w p ≤ D) (E : Exceptions P) :
    charge N w E ≤ 2 * D * fraction M E := by
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [charge, fraction, ← mul_div_assoc, mul_sum, sum_div]
  refine sum_le_sum fun p _ => ?_
  have hmass : ∑ b ∈ E p, mass N b ≤ (E p).card * (2 / (p.val:ℝ)) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := E p) (fun b _ => mass_le (hpN _ p.property) b))
  have hwp : w p ≤ D / M := (le_div_iff₀ hM').mpr ((mul_comm _ _).trans_le (hcap p))
  exact (mul_le_mul hwp hmass (sum_nonneg fun _ _ => mass_nonneg _ _)
    ((hw p).trans hwp)).trans_eq (by ring)

variable {W : Waves} {v : ∀ _ : P, Block N} {g : Block N} {ε : ℝ}

theorem comparison (hp : ∀ p ∈ P, 0 < p) (hpN : ∀ p ∈ P, p ≤ N)
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hv : LocalRows W P N 1 v) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hε : 0 ≤ ε) (E : Exceptions P)
    (he : ∀ p : P, ∀ b, b ∉ E p → Compare W b g ε) :
    ∃ a ∈ W.hull, (pair (mixture w v - front N a) g).re ≤ ε + charge N w E := by
  obtain ⟨a,ha,hA,hmax⟩ := support W g
  let A := (pair (front N a) g).re
  refine ⟨a,ha,?_⟩
  have hh : (pair (mixture w v) g).re ≤ A + ε + charge N w E := by
    rw [mixture_re, charge]
    calc
      _ ≤ ∑ p : P, w p * (A + ε + ∑ b ∈ E p, mass N b) := by
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
        exact pair_prime (hp _ p.property) (hpN _ p.property)
          (hv p) hg hmax (add_nonneg hA hε) (E p) (he p)
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
  rw [pair_sub, Complex.sub_re]
  change (pair (mixture w v) g).re - A ≤ _
  linarith only [hh]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Lift
/-! # From simultaneous local lift comparisons to a global word

The witness input concerns one arbitrary bounded word. The lift input
concerns a single uniform mixture of a specified number of rotated
witnesses, tested against the original atomic family. In particular, the
exceptional sets may depend on the mixture, but not on the local waves.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N m : ℕ} {P Q : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ ε δ D : ℝ}

/-- Only the pairing inequality is needed for each original manifold. -/
def AtomicLift (W : Waves) (atoms : Set Word) (Q : Finset ℕ) (N : ℕ)
    (T : Set (Block N)) (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
    ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
    ∀ p : Q, ∀ b, b ∉ E p → ∀ A : ℝ,
      (∀ x ∈ W.atoms, (pair (front N x) (blend f)).re ≤ A) →
        ∀ x ∈ atoms, line b x (blend f) ≤ A + ε

/-- The joint pairing hypothesis on all the original manifolds. -/
def LiftPairing (W : Waves) (Q : Finset ℕ) (N : ℕ) (T : Set (Block N))
    (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
    ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
      ∀ p : Q, ∀ b, b ∉ E p → Compare W b (blend f) ε

theorem lift_union {ι : Type*} [Fintype ι] (atoms : ι → Set Word)
    (hcover : ∀ x ∈ W.atoms, ∃ i, x ∈ atoms i) {δ : ι → ℝ}
    (h : ∀ i, AtomicLift W (atoms i) Q N T m ε (δ i)) :
    LiftPairing W Q N T m ε (∑ i, δ i) := by
  intro f hf
  choose E hE he using fun i => h i f hf
  refine ⟨union E, (fraction_union _ E).trans (sum_le_sum fun i _ => hE i), ?_⟩
  intro p b hb A hA x hx
  obtain ⟨i,hi⟩ := hcover x hx
  exact he i p b (fun hh => hb (mem_biUnion.mpr ⟨i,mem_univ i,hh⟩)) A hA x hi

/-- Explicit support size for the geometric lift. -/
def sparseSize (τ : ℝ) : ℕ := ⌈4 / τ^2⌉₊

theorem sparseSize_lower (hτ : 0 < τ) : 4 ≤ (sparseSize τ : ℝ) * τ^2 :=
  (div_le_iff₀ (by positivity : 0 < τ^2)).mp (Nat.le_ceil _)

theorem sparseSize_upper (hτ : 0 < τ) (hτ' : τ ≤ 1) : (sparseSize τ : ℝ) ≤ 5 / τ^2 := by
  have h : τ^2 ≤ 1 := (pow_le_pow_left₀ hτ.le hτ' 2).trans_eq (one_pow _)
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / τ^2)).le.trans ?_
  rw [le_div_iff₀ (by positivity : 0 < τ^2), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [h]

/-- Unit-cost conclusion for arbitrary prime weights dominated by D times
the uniform weight on Q. The support P can be strictly smaller than Q. -/
theorem weighted (hN : 0 < N) (hQ : Q.Nonempty) (hsub : P ⊆ Q)
    (hp : ∀ p ∈ P, 0 < p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hcap : ∀ p, (Q.card:ℝ) * w p ≤ D) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hm : 4 ≤ (m:ℝ) * τ^2) (hε : 0 ≤ ε)
    (hsmall : ε + 2*D*δ < τ/2) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N w T η τ) (hlift : LiftPairing W Q N T m ε δ)
    (hv : LocalRows W P N 1 v) :
    ∃ a ∈ W.hull, energy (front N a - mixture w v) ≤ η^2 := by
  by_contra! h
  obtain ⟨f,hf,hsep⟩ := separate (C := mixture w v) (W := W)
    hN hτ hm (rotations_bound hT) (fun a ha =>
      hwit.residual hr hp hw hw1 hτ hv ha (h a ha))
  have hm' : (0:ℝ) < m := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm)
    (sq_nonneg _)
  have hg := blend_bound (Nat.cast_pos.mp hm') (f := f)
    (fun i => rotations_bound hT _ (hf i))
  obtain ⟨E,hE,he⟩ := hlift f hf
  obtain ⟨a,ha,hpair⟩ := comparison hp hpN hw hw1 hv hg hε (trim hsub E)
    (fun p => he ⟨p.val,hsub p.property⟩)
  have hcharge := (charge_le (card_pos.mpr hQ) hpN hw hcap (trim hsub E)).trans
    (mul_le_mul_of_nonneg_left ((fraction_trim Q.card hsub E).trans hE) (by positivity))
  exact (not_lt_of_ge ((hsep a ha).trans (hpair.trans (add_le_add_right hcharge ε)))) hsmall

end Chowla.Minimax
end
end

-- Chowla.Minimax.Approximation
/-! # Cost-preserving prime approximation

We use the full band Q for the exceptional fractions and the actual
support P for the block and the reciprocal probability law.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N m : ℕ} {P Q : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ ε δ D K : ℝ}

theorem mixture_smul (w : P → ℝ) (v : ∀ _ : P, Block N) (t : ℝ) :
    mixture w (fun p => t • v p) = t • mixture w v := by
  funext n
  simp only [mixture, Pi.smul_apply, Complex.real_smul, mul_cav]

theorem lower_cost (hK : 0 < K) (hv : LocalRows W P N K v) :
    LocalRows W P N 1 (fun p => K⁻¹ • v p) := by
  intro p b
  obtain ⟨x,hx,h⟩ := hv p b
  have hc := hx.scale K⁻¹
  rw [inv_mul_cancel₀ hK.ne'] at hc
  exact ⟨_,hc,fun i hi => by simp only [Pi.smul_apply,h i hi]⟩

/-- General scaling step for the unscaled conclusion of the comparison theorem. -/
theorem scale (hK : 0 < K) (hv : LocalRows W P N K v)
    (h : ∀ y : ∀ _ : P, Block N, LocalRows W P N 1 y →
      ∃ a ∈ W.hull, energy (front N a - mixture w y) ≤ η^2) :
    ∃ c : Word, W.Scaled K c ∧ energy (front N c - mixture w v) ≤ (K*η)^2 := by
  obtain ⟨a,ha,he⟩ := h _ (lower_cost hK hv)
  refine ⟨K • a, ⟨a,ha,rfl⟩, ?_⟩
  rw [mixture_smul] at he
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg K)
  rw [← energy_smul, smul_sub, smul_inv_smul₀ hK.ne', ← mul_pow] at hh
  exact hh

def reciprocal (P : Finset ℕ) (p : P) : ℝ := Band.weight P p.val

theorem reciprocal_sum (hprime : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    ∑ p, reciprocal P p = 1 :=
  (sum_coe_sort P (Band.weight P)).trans (Band.sum_weight hprime hP)

/-- Part D in the exact normalization required by a single raising step. -/
theorem approximation (hP : P.Nonempty) (hsub : P ⊆ Q)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hcap : ∀ p, (Q.card:ℝ) * reciprocal P p ≤ D) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hm : 4 ≤ (m:ℝ) * τ^2) (hε : 0 ≤ ε)
    (hsmall : ε + 2*D*δ < τ/2) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N (reciprocal P) T η τ) (hlift : LiftPairing W Q N T m ε δ) :
    Approximation W P N η := by
  intro K hK v hv
  obtain ⟨p,hp⟩ := hP
  have hN := (hprime _ hp).pos.trans_le (hpN _ hp)
  exact scale (w := reciprocal P) hK hv (fun _ hy =>
    weighted hN ⟨p,hsub hp⟩ hsub (fun q hq => (hprime q hq).pos) hpN hr
      (fun p => Band.weight_nonneg _ _) (reciprocal_sum hprime ⟨p,hp⟩) hcap hD
      hτ hm hε hsmall hT hwit hlift hy)

/-- The tolerances used in the manuscript, with no implicit constants. -/
theorem calibrated (hP : P.Nonempty) (hsub : P ⊆ Q)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hcap : ∀ p, (Q.card:ℝ) * reciprocal P p ≤ D) (hD : 0 < D)
    (hτ : 0 < τ) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N (reciprocal P) T η τ)
    (hlift : LiftPairing W Q N T (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W P N η := by
  refine approximation hP hsub hprime hpN hr hcap hD.le hτ (sparseSize_lower hτ)
    (by positivity) ?_ hT hwit hlift
  rw [← mul_div_assoc]
  have he : 2 * D * τ / (40 * D) = τ / 20 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [he]
  linarith only [hτ]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Band
/-! # Finite high-order and inverse-theorem interfaces for Part D

The shorter prime band S is a subset of the full dyadic band. The only
size condition here is H ≥ 2. In particular no special factorization
of H is needed in the small-prime application.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Extract Law

variable {P H k : ℕ} {S : Finset ℕ} {D η ρ τ : ℝ}
  {W : IntegerWaves} {Good : (ℤ → ℂ) → Prop}

theorem band (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hwit : Witness W.toWaves S (P*H) (reciprocal S) (tests (P*H) Good) η τ)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η := by
  refine calibrated hS hsub (fun p hp => (mem_primes.mp (hsub hp)).2) ?_ W.relative
    (band_weight_cap hsub hD hcount) hD hτ (tests_bound hG) hwit hlift
  intro p hp
  exact (mem_primes.mp (hsub hp)).1.2.le.trans
    ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))

theorem High.approximation (h : High W S (P*H) (reciprocal S) k η ρ)
    (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hinv : ∀ f : ℤ → ℂ, (∀ x ∈ window (P*H), ‖f x‖ ≤ 1) →
      ρ ≤ finiteSupportGowersNorm k (window (P*H)) f →
        ∃ U, Good U ∧ τ ≤ ‖finiteCorrelation (window (P*H)) f U‖)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η :=
  band hS hsub hH hD hcount hτ hG (h.witness hinv) hlift

theorem High.approximation_of_inverseOn (h : High W S (P*H) (reciprocal S) k η ρ)
    (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hinv : Sieve.InverseOn k (P*H) (ρ/2) τ Good)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η :=
  h.approximation hS hsub hH hD hcount hτ hG
    (fun f hf hg => hinv f hf ((half_lt_self hρ).trans_le hg)) hlift

end Chowla.Minimax
end
end

-- Chowla.LocalLift.Problem
/-! # The local lift comparison problem

The objects carrying exceptional sets specify global lifts and every
local fiber before the residue or local test is revealed. Restricting
to a particular family of admissible observables is part of the object.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.LocalLift
open Minimax (length Exceptions fraction)

universe u

structure Problem where
  X : Type u
  allowed : (ℕ → X → ℂ) → Prop
  globalLifts : Set (ℕ → X)
  localLifts : ∀ p : ℕ, Fin p → Set (ℕ → X)

def overall {X : Type*} (N : ℕ) (F : ℕ → X → ℂ) (g : ℕ → X) : ℝ :=
  𝔼 n ∈ range N, (F n (g n)).re

def along {X : Type*} (N : ℕ) {p : ℕ} (b : Fin p) (F : ℕ → X → ℂ) (h : ℕ → X) : ℝ :=
  𝔼 i ∈ range (length N b), (F (b.val + p*i) (h i)).re

namespace Problem

/-- Comparison with every global upper bound, equivalently the supremum
bound when the global family is nonempty and bounded. -/
def Good (D : Problem) (N : ℕ) {p : ℕ} (b : Fin p) (ε : ℝ) : Prop :=
  ∀ F, D.allowed F → ∀ h ∈ D.localLifts p b, ∀ A : ℝ,
    (∀ g ∈ D.globalLifts, (𝔼 n ∈ range N, (F n (g n)).re) ≤ A) →
      (𝔼 i ∈ range (length N b), (F (b.val+p*i) (h i)).re) ≤ A + ε

/-- One exceptional set of pairs works simultaneously for all test
families and all local lifts. -/
def Holds (D : Problem) (Q : Finset ℕ) (N : ℕ) (ε δ : ℝ) : Prop :=
  ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
    ∀ p : Q, ∀ b, b ∉ E p → D.Good N b ε

variable {Q : Finset ℕ} {N p : ℕ} {b : Fin p} {D : Problem} {ε ε' δ δ' : ℝ}

lemma Good.mono (h : D.Good N b ε) (he : ε ≤ ε') : D.Good N b ε' :=
  fun F hF g hg A hA => (h F hF g hg A hA).trans (add_le_add le_rfl he)

lemma Holds.mono (h : D.Holds Q N ε δ) (he : ε ≤ ε') (hd : δ ≤ δ') :
    D.Holds Q N ε' δ' := by
  obtain ⟨E,hE,h⟩ := h
  exact ⟨E,hE.trans hd,fun p b hb => (h p b hb).mono he⟩

end Problem
end Chowla.LocalLift
end
end

-- Chowla.Minimax.Joint
/-! # Joint lift of a global test and a local orbit

This file connects the comparison problem to the phase and interval
conventions on sources. A single global test is fixed before the local
wave and its cut are chosen. Both projected orbits of any comparison
lift can be read from the joint point.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Wave LocalLift

variable {N m p : ℕ} {Q : Finset ℕ} {A : Source}
  {T : Set (Block N)} {ε δ : ℝ} {U : Set (ℤ → ℂ)}

/-- Extend an interval in the local index to the ambient coordinates. -/
def ambient (b : Fin p) (I : Set ℤ) : Set ℤ :=
  (fun n : ℤ => (n-b.val) / (p:ℤ)) ⁻¹' I

theorem ambient_interval (b : Fin p) {I : Set ℤ} (hI : I.OrdConnected) :
    (ambient b I).OrdConnected := by
  have hp : (0:ℤ) < p := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  exact hI.preimage_mono fun _ _ hxy => Int.ediv_le_ediv hp (sub_le_sub hxy le_rfl)

theorem ambient_mem (b : Fin p) (I : Set ℤ) (i : ℕ) :
    ((b.val + p*i : ℕ) : ℤ) ∈ ambient b I ↔ (i : ℤ) ∈ I := by
  have hp : (0:ℤ) < p := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  simp only [ambient, Set.mem_preimage, Nat.cast_add, Nat.cast_mul, add_sub_cancel_left,
    Int.mul_ediv_cancel_left _ hp.ne']

def jointTest {X : Type*} (φ ψ : X → ℂ) (z : ℂ) (I : Set ℤ) (n : ℕ) (x : X) : ℂ :=
  if (n : ℤ) ∈ I then z * ψ x * conj (φ x) else 0

/-- The atoms whose uncut orbits come from a single original family. -/
def pieces (U : Set (ℤ → ℂ)) : Set Word :=
  {x | ∃ u ∈ U, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ i, x i = if (i:ℤ) ∈ I then z * u i else 0}

theorem pieces_cover {ι : Type*} (U : ι → Set (ℤ → ℂ))
    (h : ∀ u ∈ A.tests, ∃ i, u ∈ U i) :
    ∀ x ∈ A.system.atoms, ∃ i, x ∈ pieces (U i) := by
  rintro _ ⟨a,⟨u,hu,z,hz,I,hI,he⟩,rfl⟩
  obtain ⟨j,hj⟩ := h u hu
  exact ⟨j,u,hj,z,hz,I,hI,fun i => he i⟩

theorem pair_range (x : Word) (g : Block N) :
    (pair (front N x) g).re = 𝔼 n ∈ range N, (x n * conj (pad g n)).re := by
  rw [pair_re, expect_eq_sum_div_card, card_range,
    ← Fin.sum_univ_eq_sum_range (fun n => (x n * conj (pad g n)).re) N]
  simp only [avg, uniformLaw, Fintype.card_fin, front, pad_apply, inv_mul_eq_div, ← sum_div]

universe u

/-- The two orbit identities on the joint model, and the family of tests
needed from the comparison theorem. This places no regularity requirements
on orbit coordinates beyond the admissibility of the displayed tests. -/
def Joint (D : Problem.{u}) (A : Source) (Q : Finset ℕ) (U : Set (ℤ → ℂ))
    (g : Block N) : Prop :=
  ∃ φ : D.X → ℂ, ∀ u ∈ U, ∃ ψ : D.X → ℂ,
    (∀ z : ℂ, ‖z‖ = 1 → ∀ I : Set ℤ, I.OrdConnected → D.allowed (jointTest φ ψ z I)) ∧
    (∀ p : Q, ∀ b : Fin p.val, ∃ h ∈ D.localLifts p.val b, ∀ i < length N b,
      φ (h i) = pad g (b.val + p.val*i) ∧ ψ (h i) = u i) ∧
    (∀ t ∈ D.globalLifts, ∃ y ∈ A.tests, ∀ n < N,
      φ (t n) = pad g n ∧ ψ (t n) = y n)

theorem joint_atomic
    (h : ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
      ∃ D : Problem.{u}, Joint D A Q U (blend f) ∧ D.Holds Q N ε δ) :
    AtomicLift A.system (pieces U) Q N T m ε δ := by
  intro f hf
  obtain ⟨D,⟨φ,hφ⟩,E,hE,hgood⟩ := h f hf
  refine ⟨E,hE,?_⟩
  rintro p b hb a ha x ⟨v,hv,z,hz,I,hI,hx⟩
  obtain ⟨ψ,hadm,hl,hg⟩ := hφ v hv
  obtain ⟨r,hr,hr'⟩ := hl p b
  have hbound := hgood p b hb _ (hadm z hz _ (ambient_interval b hI)) r hr a
  have hpair : line b x (blend f) =
      𝔼 i ∈ range (length N b), (jointTest φ ψ z (ambient b I) (b.val+p.val*i) (r i)).re := by
    refine expect_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := hr' i (mem_range.mp hi)
    rw [hx, jointTest, h₁, h₂, ambient_mem]
    split <;> simp
  rw [hpair]
  refine hbound fun t ht => ?_
  obtain ⟨y,hy,hy'⟩ := hg t ht
  let a' := fun n : ℤ => if n ∈ ambient b I then z * y n else 0
  have hat := ha _ (A.mem_system (a := a') ⟨y,hy,z,hz,_,ambient_interval b hI,fun _ => rfl⟩)
  rw [pair_range] at hat
  refine Eq.trans_le (expect_congr rfl fun n hn => ?_) hat
  obtain ⟨h₁,h₂⟩ := hy' n (mem_range.mp hn)
  dsimp only [jointTest,a']
  rw [h₁,h₂]
  split <;> simp

/-- Use a different simultaneous comparison problem for each original
manifold. The same sparse mixture is fixed throughout. -/
theorem joint_lift {ι : Type*} [Fintype ι] (U : ι → Set (ℤ → ℂ))
    (hcover : ∀ u ∈ A.tests, ∃ i, u ∈ U i) {d : ι → ℝ} (hd : ∑ i, d i ≤ δ)
    (h : ∀ i, ∀ f : Fin m → Block N, (∀ j, f j ∈ rotations T) →
      ∃ D : Problem.{u}, Joint D A Q (U i) (blend f) ∧ D.Holds Q N ε (d i)) :
    LiftPairing A.system Q N T m ε δ := by
  intro f hf
  obtain ⟨E,hE,hg⟩ := lift_union (fun i => pieces (U i)) (pieces_cover U hcover)
    (fun i => joint_atomic (h i)) f hf
  exact ⟨E,hE.trans hd,hg⟩

end Chowla.Minimax
end
end

-- Chowla.Minimax.Allowed
/-! # Admissibility of the joint test with one cut

A single order-connected set uses at most three pieces. The two
observables are multiplied after conjugating the test on the base.
-/

noncomputable section
noncomputable section
open scoped Classical ComplexConjugate

namespace Chowla.Minimax

variable {Q N : ℕ} {I : Set ℤ} {X : Type*} {d : X → X → ℝ}

def cell (I : Set ℤ) (n : ℕ) : ℕ :=
  if (n:ℤ) ∈ I then 1 else if ∃ a ∈ I, a ≤ (n:ℤ) then 2 else 0

lemma cell_lt (I : Set ℤ) (n : ℕ) : cell I n < 3 := by
  unfold cell
  split_ifs <;> decide

lemma cell_mem (I : Set ℤ) (n : ℕ) : cell I n = 1 ↔ (n:ℤ) ∈ I := by
  unfold cell
  split_ifs <;> simp_all

lemma cell_mono (hI : I.OrdConnected) : Monotone (cell I) := by
  intro n m hnm
  have h : (n:ℤ) ≤ m := by exact_mod_cast hnm
  unfold cell
  by_cases hn : (n:ℤ) ∈ I
  · rw [ite_eq_left hn,ite_eq_left (show ∃ a ∈ I, a ≤ (m:ℤ) from ⟨_,hn,h⟩)]
    split <;> decide
  rw [ite_eq_right hn]
  by_cases h' : ∃ a ∈ I, a ≤ (n:ℤ)
  · rw [ite_eq_left h']
    obtain ⟨a,ha,han⟩ := h'
    have hm : (m:ℤ) ∉ I := fun hm => hn (hI.out ha hm (Set.mem_Icc.mpr ⟨han,h⟩))
    rw [ite_eq_right hm,ite_eq_left (show ∃ a ∈ I, a ≤ (m:ℤ) from ⟨_,ha,han.trans h⟩)]
  · rw [ite_eq_right h']
    exact Nat.zero_le _

def cellLabel (hQ : 3 ≤ Q) (I : Set ℤ) (n : ℕ) : Fin Q :=
  ⟨cell I n,(cell_lt I n).trans_le hQ⟩

lemma cell_connected (hQ : 3 ≤ Q) (hI : I.OrdConnected) (i : Fin Q) :
    ((cellLabel hQ I) ⁻¹' {i}).OrdConnected := by
  have hm : Monotone (cellLabel hQ I) := fun _ _ h => cell_mono hI h
  exact Set.ordConnected_singleton.preimage_mono hm

/-- A bound for a single factor in a joint observation. -/
structure Regular (d : X → X → ℝ) (K : ℝ) (φ : X → ℂ) : Prop where
  bound : ∀ x, ‖φ x‖ ≤ 1
  lip : ∀ x y, ‖φ x - φ y‖ ≤ K * d x y

variable {K L : ℝ} {φ ψ : X → ℂ} {z : ℂ}

theorem joint_lip (hφ : Regular d K φ) (hψ : Regular d L ψ)
    (hz : ‖z‖ = 1) (x y : X) :
    ‖z * ψ x * conj (φ x) - z * ψ y * conj (φ y)‖ ≤ (K+L) * d x y := by
  have hx : ‖z * ψ x‖ ≤ 1 := by rw [norm_mul,hz,one_mul]; exact hψ.bound x
  have hy : ‖conj (φ y)‖ ≤ 1 := by rw [Complex.norm_conj]; exact hφ.bound y
  rw [show z * ψ x * conj (φ x) - z * ψ y * conj (φ y) =
    z * ψ x * conj (φ x - φ y) + (z * (ψ x - ψ y)) * conj (φ y) by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (z * ψ x), Complex.norm_conj, norm_mul (z * _), norm_mul z (ψ x - ψ y), hz, one_mul,
    (add_mul)]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (hφ.lip x y))
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (hψ.lip x y))

theorem joint_allowed (hd : ∀ x y, 0 ≤ d x y)
    (hφ : Regular d K φ) (hψ : Regular d L ψ)
    (hQ : 3 ≤ Q) (hKL : K+L ≤ Q) (hz : ‖z‖ = 1) (hI : I.OrdConnected) :
    LocalSieve.Allowed N Q d (jointTest φ ψ z I) := by
  refine ⟨?_,1,by decide,by omega,cellLabel hQ I,cell_connected hQ hI,?_⟩
  · intro n hn x
    unfold jointTest
    split
    · rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hφ.bound _)).trans (hψ.bound _)
    · simp
  intro n hn m hm hc _ x y
  have he : cell I n = cell I m := congrArg Fin.val hc
  have hi : (n:ℤ) ∈ I ↔ (m:ℤ) ∈ I := by rw [← cell_mem, ← cell_mem, he]
  unfold jointTest
  rw [hi]
  split
  · exact (joint_lip hφ hψ hz x y).trans
      ((mul_le_mul_of_nonneg_right hKL (hd x y)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _)))
  · rw [sub_self,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (abs_nonneg _) (hd x y))

end Chowla.Minimax
end
end

-- Chowla.LocalLift.Induction
/-! # Descent in the kernel dimension

At one node there is a single list of children, independent of the prime,
residue, test and local lift. A child may be chosen after seeing all four.
The size of the list is fixed before choosing the next inverse tolerance.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift
open Minimax (Exceptions fraction)

universe u
namespace Problem
variable {D D' : Problem.{u}} {N p : ℕ} {b : Fin p} {Q : Finset ℕ}
  {F : ℕ → D.X → ℂ} {h : ℕ → D.X} {η ε δ gap loss : ℝ}
  {M : ℕ} {A : Problem.{u} → Prop}

/-- A comparison of one local mean with another. Every global upper
bound for the input is also an upper bound for the child test. -/
def Transfer (D D' : Problem.{u}) (N : ℕ) {p : ℕ} (b : Fin p)
    (F : ℕ → D.X → ℂ) (h : ℕ → D.X) (η : ℝ) : Prop :=
  ∃ F', D'.allowed F' ∧ ∃ h' ∈ D'.localLifts p b,
    along N b F h ≤ along N b F' h' + η ∧
    ∀ a : ℝ, (∀ g ∈ D.globalLifts, overall N F g ≤ a) →
      ∀ g' ∈ D'.globalLifts, overall N F' g' ≤ a

lemma Transfer.le (htr : D.Transfer D' N b F h η) (hc : D'.Good N b ε)
    {a : ℝ} (ha : ∀ g ∈ D.globalLifts, overall N F g ≤ a) :
    along N b F h ≤ a + (ε + η) := by
  obtain ⟨F',hF',h',hh',hl,hg⟩ := htr
  exact hl.trans ((add_le_add (hc F' hF' h' hh' a (hg a ha)) le_rfl).trans_eq (add_assoc ..))

/-- A single descent. The first exceptional set pays for recurrence at
this node. The list is quantified before any local data. -/
def Step (D : Problem.{u}) (Q : Finset ℕ) (N : ℕ) (gap loss : ℝ)
    (M : ℕ) (A : Problem.{u} → Prop) : Prop :=
  ∃ E : Exceptions Q, fraction Q.card E ≤ loss ∧
    ∃ S : Finset Problem.{u}, S.card ≤ M ∧ (∀ D' ∈ S, A D') ∧
      ∀ p : Q, ∀ b, b ∉ E p → ∀ F, D.allowed F → ∀ h ∈ D.localLifts p b,
        ∃ D' ∈ S, D.Transfer D' N b F h gap

lemma fraction_add (E E' : Exceptions Q) :
    fraction Q.card (fun p => E p ∪ E' p) ≤ fraction Q.card E + fraction Q.card E' := by
  unfold fraction
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun p _ => ?_
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..)) (Nat.cast_nonneg _)

lemma Step.holds (hstep : D.Step Q N gap loss M A)
    (ih : ∀ D', A D' → D'.Holds Q N ε δ) (hδ : 0 ≤ δ) :
    D.Holds Q N (ε + gap) (loss + M * δ) := by
  classical
  obtain ⟨E,hE,S,hS,hA,htr⟩ := hstep
  choose Es hEs hgood using fun i : S => ih i.val (hA i.val i.property)
  refine ⟨fun p => E p ∪ Minimax.union Es p, ?_, ?_⟩
  · refine (fraction_add ..).trans (add_le_add hE ((Minimax.fraction_union _ _).trans ?_))
    calc
      _ ≤ ∑ _ : S, δ := sum_le_sum fun i _ => hEs i
      _ = S.card * δ := by simp [nsmul_eq_mul]
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hδ
  · intro p b hb F hF h hh a ha
    obtain ⟨D',hD',hc⟩ := htr p b (fun he => hb (mem_union_left _ he)) F hF h hh
    refine hc.le (hgood ⟨D',hD'⟩ p b ?_) ha
    exact fun he => hb (mem_union_right _ (mem_biUnion.mpr ⟨⟨D',hD'⟩,mem_univ _,he⟩))

lemma Step.quota {t t' : ℕ} (ht : 0 < t)
    (hstep : D.Step Q N (1 / (2 * (t : ℝ))) (1 / (2 * (t : ℝ))) M A)
    (hnext : 2 * t * (M+1) ≤ t')
    (ih : ∀ D', A D' → D'.Holds Q N (1 / (t':ℝ)) (1 / (t':ℝ))) :
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) := by
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast ht
  have ht' : 2 * (t:ℝ) * (M+1) ≤ t' := by exact_mod_cast hnext
  have ht'₀ : 0 < (t' : ℝ) := lt_of_lt_of_le (by positivity) ht'
  have haux : 1 / (2 * (t:ℝ)) + 1 / (2 * (t:ℝ)) = 1 / (t:ℝ) := by field_simp; ring
  have ha : ((M:ℝ)+1) * (1 / (t':ℝ)) ≤ 1 / (2 * (t:ℝ)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ ht'₀ (by positivity), one_mul, mul_comm]
    exact ht'
  refine (hstep.holds ih (by positivity)).mono ?_ ?_
  · rw [← haux]
    refine add_le_add (le_trans ?_ ha) le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg M) : (1:ℝ) ≤ M + 1)
      (by positivity : 0 ≤ 1 / (t':ℝ))
  · rw [← haux]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1 / (t':ℝ))).trans ha)

end Problem

/-- The admissible class at remaining dimension `k` and complexity
scale `t` may include all smaller dimensions. `Ready` contains the
analytic and size hypotheses. Their use is confined to the finitely
many scales actually reached by descent. -/
structure Scheme (Q : Finset ℕ) (N : ℕ) where
  cls : ℕ → ℕ → Problem.{u} → Prop
  ready : ℕ → Prop
  count : ℕ → ℕ
  enlarge : ℕ → ℕ
  budget : ∀ t, 0 < t → ready t → 2 * t * (count t + 1) ≤ enlarge t
  terminal : ∀ t, 0 < t → ready t → ∀ D, cls 0 t D →
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ))
  reduce : ∀ k t, 0 < t → ready t → ∀ D, cls (k+1) t D →
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) ∨
    D.Step Q N (1 / (2 * (t:ℝ))) (1 / (2 * (t:ℝ))) (count t) (cls k (enlarge t))

theorem Scheme.induct {Q : Finset ℕ} {N : ℕ} (s : Scheme Q N) {k t : ℕ}
    (ht : 0 < t) (hr : ∀ j ≤ k, s.ready (s.enlarge^[j] t))
    {D : Problem} (hD : s.cls k t D) :
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) := by
  induction k generalizing t D with
  | zero => exact s.terminal t ht (hr 0 le_rfl) D hD
  | succ k ih =>
    have h : s.ready t := hr 0 (Nat.zero_le _)
    rcases s.reduce k t ht h D hD with done | step
    · exact done
    have he := s.budget t ht h
    refine step.quota ht he (fun D' hD' => ih (lt_of_lt_of_le (by positivity) he) ?_ hD')
    intro j hj
    rw [← Function.iterate_succ_apply]
    exact hr (j+1) (Nat.succ_le_succ hj)

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Orbit
/-! # Polynomial lift problems

We distinguish the group of trajectories from the compact space in
which their values are read. The target is an ambient group of
trajectories. In particular the target of a subgroup child can still
be represented in the same group as its parent.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift
open scoped BigOperators
open LocalSieve
open Transport (Action)
open Minimax (length Exceptions fraction)

universe u v w w'
variable {G : Type v} {J : Type w} {J' : Type w'} {X Y : Type u}
  [Group G] [Group J] [Group J']

structure Orbit (G J X : Type*) [Group G] [Group J] where
  π : J →* G
  read : J → ℕ → X
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y

namespace Orbit

def problem (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ) : Problem where
  X := X
  allowed := Allowed N Q D.d
  globalLifts := {u | ∃ h, D.π h = g ∧ D.read h = u}
  localLifts p b := {u | ∃ h, D.π h = L p b g ∧ D.read h = u}

variable {D : Orbit G J X} {D' : Orbit G J' Y}
  {N Q K p : ℕ} {g : G} {L : Action G} {b : Fin p} {ε δ : ℝ}

/-- The base case needs only injectivity on the original source and one
known lift of `g`. Existence of an inverse homomorphism is unnecessary. -/
theorem terminal {S : Finset ℕ} (h : J) (hh : D.π h = g)
    (inj : Function.Injective D.π) (l : Action J)
    (nat : ∀ (p : S) (b : Fin p.val), D.π (l p b h) = L p b g)
    (res : ∀ (p : S) (b : Fin p.val) (i : ℕ), D.read (l p b h) i = D.read h (b.val+p.val*i))
    (sieve : ∃ E : Exceptions S, fraction S.card E ≤ δ ∧
      ∀ (p : S) b, b ∉ E p → ∀ F, Allowed N Q D.d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (D.read h (b.val+p.val*i))).re)
          ≤ overall N F (D.read h) + ε) :
    (D.problem L g N Q).Holds S N ε δ := by
  obtain ⟨E,hE,he⟩ := sieve
  refine ⟨E,hE,?_⟩
  rintro p b hb F hF - ⟨h',hh',rfl⟩ a ha
  have hq := inj (hh'.trans (nat p b).symm)
  subst h'
  specialize he p b hb F hF
  simp_rw [res p b]
  exact he.trans (add_le_add (ha (D.read h) ⟨h,hh,rfl⟩) le_rfl)

/-- A time-dependent change of variables. It implements a local
equality of values and sends every child trajectory to a global lift.
The changed family gets a period multiplied by `r`. -/
theorem change {M r : ℕ} (F : ℕ → X → ℂ) (hF : Allowed N Q D.d F)
    (φ : ℕ → Y → X) (hr : 0 < r) (hd : Distortion N r M D.d D'.d φ)
    (hsize : Q * r ≤ K) (hLip : Q * (M+1) ≤ K)
    (g' : G) (h : J) (h' : J') (hh' : D'.π h' = L p b g')
    (hl : ∀ i < length N b, φ (b.val+p*i) (D'.read h' i) = D.read h i)
    (hg : ∀ u, D'.π u = g' → ∃ v, D.π v = g ∧ ∀ n < N, φ n (D'.read u n) = D.read v n)
    (hε : 0 ≤ ε) :
    (D.problem L g N Q).Transfer (D'.problem L g' N K) N b F (D.read h) ε := by
  refine ⟨_,pullback hF φ hr D'.nonneg hd hsize hLip,_,⟨h',hh',rfl⟩,?_,?_⟩
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) hε
    exact expect_congr rfl (fun i hi => by rw [← hl i (mem_range.mp hi)])
  · rintro a ha - ⟨u,hu,rfl⟩
    obtain ⟨v,hv,h⟩ := hg u hu
    refine (le_of_eq ?_).trans (ha (D.read v) ⟨v,hv,rfl⟩)
    exact expect_congr rfl (fun n hn => by rw [← h n (mem_range.mp hn)])

end Orbit
end Chowla.LocalLift
end
end

-- Chowla.Minimax.Track
/-! # Direct products of polynomial orbit groups and their tests

The witness is the uniform mean of one observable on each factor. A sup
distance on the finite product keeps its Lipschitz constant independent of
the number of factors. Taking one extra factor contains the local orbit.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Wave LocalLift

/-- A group of trajectories, a quotient in which they are read, and the
affine restriction maps of the trajectory group. -/
structure Track where
  G : Type
  [group : Group G]
  X : Type
  read : G → ℕ → X
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  L : Transport.Action G
  sample : ∀ (p : ℕ) (b : Fin p) (g : G) (n : ℕ),
    read (L p b g) n = read g (b.val+p*n)

instance instTrackGroup (A : Track) : Group A.G := A.group

namespace Track

variable {m N : ℕ} {K L : ℝ}

def product (A B : Track) : Orbit A.G (A.G × B.G) (A.X × B.X) where
  π := MonoidHom.fst _ _
  read u n := (A.read u.1 n,B.read u.2 n)
  d x y := max (A.d x.1 y.1) (B.d x.2 y.2)
  nonneg _ _ := le_max_of_le_left (A.nonneg _ _)

def bundle (T : Fin m → Track) : Track where
  G := ∀ i, (T i).G
  X := ∀ i, (T i).X
  read g n i := (T i).read (g i) n
  d x y := ⨆ i, (T i).d (x i) (y i)
  nonneg x y := Real.iSup_nonneg fun i => (T i).nonneg (x i) (y i)
  L p b := MonoidHom.pi fun i => ((T i).L p b).comp (Pi.evalMonoidHom (fun i => (T i).G) i)
  sample p b g n := funext fun i => (T i).sample p b (g i) n

theorem coord_le (T : Fin m → Track) (x y : ∀ i, (T i).X) (i : Fin m) :
    (T i).d (x i) (y i) ≤ (bundle T).d x y :=
  le_ciSup (f := fun i => (T i).d (x i) (y i)) (Set.finite_range _).bddAbove i

/-- Evaluation on the base product is a normalized finite sum. -/
def mean (T : Fin m → Track) (φ : ∀ i, (T i).X → ℂ) :
    (∀ i, (T i).X) → ℂ := fun x => cav (uniformLaw _) (fun i => φ i (x i))

theorem regular_mean {T : Fin m → Track} {φ : ∀ i, (T i).X → ℂ}
    (hm : 0 < m) (hK : 0 ≤ K) (hφ : ∀ i, Regular (T i).d K (φ i)) :
    Regular (bundle T).d K (mean T φ) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  constructor
  · intro x
    exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i => (hφ i).bound _
  intro x y
  change (∀ i, (T i).X) at x y
  rw [mean, mean, ← cav_sub]
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i =>
    ((hφ i).lip (x i) (y i)).trans (mul_le_mul_of_nonneg_left (coord_le T x y i) hK)

theorem regular_phase {A : Track} {φ : A.X → ℂ} (h : Regular A.d K φ)
    {z : ℂ} (hz : ‖z‖ = 1) : Regular A.d K (fun x => z * φ x) := by
  constructor
  · intro x
    rw [norm_mul,hz,one_mul]
    exact h.bound x
  · intro x y
    rw [← mul_sub,norm_mul,hz,one_mul]
    exact h.lip x y

theorem regular_fst {A : Track} (B : Track) {φ : A.X → ℂ} (hK : 0 ≤ K)
    (h : Regular A.d K φ) : Regular (A.product B).d K (fun x => φ x.1) :=
  ⟨fun _ => h.bound _, fun _ _ =>
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)⟩

theorem regular_snd (A : Track) {B : Track} {ψ : B.X → ℂ} (hL : 0 ≤ L)
    (h : Regular B.d L ψ) : Regular (A.product B).d L (fun x => ψ x.2) :=
  ⟨fun _ => h.bound _, fun _ _ =>
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)⟩

/-- Realization of a finite word along a trajectory. -/
def Realizes (B : Track) (K : ℝ) (x : Block N) : Prop :=
  ∃ g : B.G, ∃ φ : B.X → ℂ, Regular B.d K φ ∧
    ∀ n < N, φ (B.read g n) = pad x n

theorem realizes_mean {T : Fin m → Track} {f : Fin m → Block N} (hm : 0 < m)
    (hK : 0 ≤ K) (h : ∀ i, (T i).Realizes K (f i)) :
    (bundle T).Realizes K (blend f) := by
  choose g φ hφ he using h
  refine ⟨g, mean T φ, regular_mean hm hK hφ, ?_⟩
  intro n hn
  rw [pad,dite_eq_left hn]
  change cav (uniformLaw _) (fun i => φ i ((T i).read (g i) n)) =
    cav (uniformLaw _) (fun i => f i ⟨n,hn⟩)
  exact cav_congr fun i => by rw [he i n hn,pad,dite_eq_left hn]

/-- Pointwise realization of a witness class, with the choice of space
made separately for each witness. -/
def Tests (allow : Track → Prop) (K : ℝ) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ u, Good u → ∃ B : Track, allow B ∧
    ∃ g : B.G, ∃ φ : B.X → ℂ, Regular B.d K φ ∧ ∀ n, φ (B.read g n) = u n

theorem Tests.rotated {allow : Track → Prop} {Good : (ℤ → ℂ) → Prop}
    (h : Tests allow K Good) {x : Block N}
    (hx : x ∈ rotations {f | ∃ u, Good u ∧ f = fun i : Fin N => u i.val}) :
    ∃ B : Track, allow B ∧ B.Realizes K x := by
  obtain ⟨_,⟨u,hu,rfl⟩,z,hz,rfl⟩ := hx
  obtain ⟨B,hB,g,φ,hφ,he⟩ := h u hu
  refine ⟨B,hB,g,_,regular_phase hφ hz,?_⟩
  intro n hn
  rw [he,pad,dite_eq_left hn]
  rfl

/-- One source family on a fixed model. Varying the polynomial orbit
does not leave the original family of allowed tests. -/
def SourceModel (B : Track) (A : Source) (L : ℝ) (U : Set (ℤ → ℂ)) : Prop :=
  ∀ u ∈ U, ∃ ψ : B.X → ℂ, Regular B.d L ψ ∧
    (∃ t : B.G, ∀ n, ψ (B.read t n) = u n) ∧
    ∀ t : B.G, ∃ y ∈ A.tests, ∀ n, ψ (B.read t n) = y n

/-- The quantitative comparison required of each genuine product
projection. It is independent of all observable choices. -/
def Comparison (A B : Track) (S : Finset ℕ) (N : ℕ) (K L ε δ : ℝ) : Prop :=
  ∀ g : A.G, ∃ Q : ℕ, 3 ≤ Q ∧ K+L ≤ Q ∧
    ((A.product B).problem A.L g N Q).Holds S N ε δ

variable {A : Source} {B R : Track} {S : Finset ℕ} {U : Set (ℤ → ℂ)} {ε δ : ℝ}

theorem joint_of_comparison {g : Block N}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (h : R.Realizes K g)
    (hB : B.SourceModel A L U) (hc : R.Comparison B S N K L ε δ) :
    ∃ D : Problem.{0}, Joint D A S U g ∧ D.Holds S N ε δ := by
  obtain ⟨r,φ,hφ,he⟩ := h
  obtain ⟨Q,hQ,hKL,hcomp⟩ := hc r
  refine ⟨(R.product B).problem R.L r N Q,?_,hcomp⟩
  refine ⟨fun x => φ x.1, ?_⟩
  intro u hu
  obtain ⟨ψ,hψ,⟨t,ht⟩,hy⟩ := hB u hu
  refine ⟨fun x => ψ x.2,?_,?_,?_⟩
  · intro z hz I hI
    exact joint_allowed (R.product B).nonneg (regular_fst B hK hφ)
      (regular_snd R hL hψ) hQ hKL hz hI
  · intro p b
    let l := (R.L p b r,t)
    refine ⟨_,⟨l,rfl,rfl⟩,?_⟩
    intro i hi
    refine ⟨?_,ht i⟩
    change φ (R.read (R.L p b r) i) = _
    rw [R.sample,he _ (lt_length.mp hi)]
  · rintro _ ⟨⟨r',t'⟩,hr,rfl⟩
    change r' = r at hr
    subst r'
    obtain ⟨y,hy',hy''⟩ := hy t'
    exact ⟨y,hy',fun n hn => ⟨he n hn,hy'' n⟩⟩

end Track
end Chowla.Minimax
end
end

-- Chowla.Minimax.Polynomial
/-! # The multiplicative group of polynomial trajectories as a track -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Minimax

variable {V : Type} [LieRing V] [LieAlgebra ℚ V] {s : ℕ}
  (F : NilpotentLieFiltration V s) (Γ : Subgroup F.Group) [M : MetricSpace (F.Group ⧸ Γ)]

def polynomial : Track where
  G := Transport.Orbit F
  X := F.Group ⧸ Γ
  read g n := OrbitNet.point F Γ g n
  d := dist
  nonneg _ _ := dist_nonneg
  L := Transport.progression F
  sample p b g n := by
    unfold OrbitNet.point
    rw [Transport.progression_eval, Nat.cast_add, Nat.cast_mul]

theorem polynomial_eval (p : ℕ) (b : Fin p) (g : Transport.Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) ((polynomial F Γ).L p b g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => b.val+p*n) g :=
  Transport.progression_eval _ _ _ _

theorem polynomial_log (p : ℕ) (b : Fin p) (g : Transport.Orbit F) :
    ((polynomial F Γ).L p b g : Transport.Orbit F).log =
      weightedDilation (fun _ : Unit => 1) (p:ℚ)
        (translate (fun _ => (b.val:ℚ)) g.log) :=
  Transport.progression_log _ _ _

end Chowla.Minimax
end
end

-- Chowla.LocalLift.Branches
/-! # Finite lists and prime exceptions in the descent

One branch suffices for the quotient. Each possible subgroup from
local factorization contributes a branch, with a list of global
factor pairs and (possibly varying) finitely many lattice choices.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.LocalLift.Problem
open Minimax (Exceptions fraction)
open Law (primes)

universe u

abbrev Case (D : Problem.{u}) :=
  ∀ p : ℕ, Fin p → (ℕ → D.X → ℂ) → (ℕ → D.X) → Prop

def Branch (D : Problem.{u}) (P N : ℕ) (gap : ℝ) (T c M : ℕ)
    (A : Problem.{u} → Prop) (R : D.Case) : Prop :=
  ∃ E ⊆ primes P, T * E.card ≤ c * (primes P).card ∧
    ∃ S : Finset Problem.{u}, S.card ≤ M ∧ (∀ D' ∈ S, A D') ∧
      ∀ p ∈ primes P, p ∉ E → ∀ (b : Fin p) F, D.allowed F →
        ∀ h ∈ D.localLifts p b, R p b F h →
          ∃ D' ∈ S, D.Transfer D' N b F h gap

variable {D : Problem.{u}} {P N T c M : ℕ} {gap : ℝ} {A : Problem.{u} → Prop} {R : D.Case}

lemma Branch.singleton (D' : Problem.{u}) (ha : A D')
    (h : ∀ p ∈ primes P, ∀ (b : Fin p) F, D.allowed F →
      ∀ u ∈ D.localLifts p b, R p b F u → D.Transfer D' N b F u gap) :
    D.Branch P N gap T 0 1 A R := by
  classical
  refine ⟨∅,empty_subset _,by simp,{D'},le_of_eq (card_singleton _),?_,?_⟩
  · simpa using ha
  · exact fun p hp _ b F hF u hu hR =>
      ⟨D',mem_singleton_self _,h p hp b F hF u hu hR⟩

lemma Branch.pair {c' M' : ℕ} {R' : D.Case}
    (h : D.Branch P N gap T c M A R) (h' : D.Branch P N gap T c' M' A R') :
    D.Branch P N gap T (c+c') (M+M') A (fun p b F u => R p b F u ∨ R' p b F u) := by
  classical
  obtain ⟨E,hE,he,S,hS,hA,h⟩ := h
  obtain ⟨E',hE',he',S',hS',hA',h'⟩ := h'
  refine ⟨E ∪ E', union_subset hE hE', ?_, S ∪ S',
    (card_union_le ..).trans (Nat.add_le_add hS hS'),?_,?_⟩
  · rw [add_mul]
    exact (Nat.mul_le_mul_left _ (card_union_le ..)).trans
      ((mul_add ..).trans_le (Nat.add_le_add he he'))
  · intro D' hd
    exact (mem_union.mp hd).elim (hA D') (hA' D')
  · intro p hp ne b F hF u hu hr
    rcases hr with hr|hr
    · obtain ⟨D',hD',ht⟩ := h p hp (fun he => ne (mem_union_left _ he)) b F hF u hu hr
      exact ⟨D',mem_union_left _ hD',ht⟩
    · obtain ⟨D',hD',ht⟩ := h' p hp (fun he => ne (mem_union_right _ he)) b F hF u hu hr
      exact ⟨D',mem_union_right _ hD',ht⟩

lemma Branch.collect {ι : Type*} [Fintype ι] (R : ι → D.Case)
    (h : ∀ i, D.Branch P N gap T c M A (R i)) :
    D.Branch P N gap T (Fintype.card ι * c) (Fintype.card ι * M) A
      (fun p b F u => ∃ i, R i p b F u) := by
  classical
  unfold Branch at h
  choose E hE he S hS hA h using h
  refine ⟨univ.biUnion E,?_,?_,univ.biUnion S,?_,?_,?_⟩
  · exact biUnion_subset.mpr fun i _ => hE i
  · calc
      _ ≤ T * ∑ i, (E i).card := Nat.mul_le_mul_left T card_biUnion_le
      _ = ∑ i, T * (E i).card := mul_sum ..
      _ ≤ ∑ _ : ι, c * (primes P).card := sum_le_sum fun i _ => he i
      _ = _ := by simp [mul_assoc]
  · refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) fun i _ => hS i
  · intro D' hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    exact hA i _ hi
  · rintro p hp ne b F hF u hu ⟨i,hr⟩
    obtain ⟨D',hD',ht⟩ := h i p hp
      (fun hi => ne (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)) b F hF u hu hr
    exact ⟨D',mem_biUnion.mpr ⟨i,mem_univ _,hD'⟩,ht⟩

/-- Lift a bad prime to all its residues. No assumption on nonemptiness
of the prime band is needed. -/
def bad (S E : Finset ℕ) : Exceptions S :=
  fun p => if p.val ∈ E then univ else ∅

lemma fraction_bad (S E : Finset ℕ) :
    fraction S.card (bad S E) ≤ (E.card : ℝ) / S.card := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let s : Finset S := univ.filter (fun p => p.val ∈ E)
  have hcard : s.card ≤ E.card := by
    refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    exact fun p hp => (mem_filter.mp hp).2
  calc
    _ ≤ ∑ p : S, if p.val ∈ E then (1:ℝ) else 0 := by
      refine sum_le_sum fun p _ => ?_
      by_cases hp : p.val ∈ E
      · simp only [bad,ite_eq_left hp,card_univ,Fintype.card_fin]
        exact div_self_le_one _
      · simp [bad,hp]
    _ = s.card := by rw [← sum_filter]; simp [s]
    _ ≤ _ := Nat.cast_le.mpr hcard

lemma Branch.step {t : ℕ} (h : D.Branch P N gap T c M A R)
    (ht : 0 < t) (hT : 0 < T) (hbudget : 2*t*c ≤ T)
    (hall : ∀ p ∈ primes P, ∀ (b : Fin p) F, D.allowed F →
      ∀ u ∈ D.localLifts p b, R p b F u) :
    D.Step (primes P) N gap (1 / (2 * (t:ℝ))) M A := by
  obtain ⟨E,hE,he,S,hS,hA,h⟩ := h
  refine ⟨bad (primes P) E,?_,S,hS,hA,?_⟩
  · refine (fraction_bad ..).trans ?_
    have hn : 2*t*E.card ≤ (primes P).card := by
      apply Nat.le_of_mul_le_mul_left _ hT
      calc
        _ = 2*t*(T*E.card) := by ring
        _ ≤ 2*t*(c*(primes P).card) := Nat.mul_le_mul_left _ he
        _ ≤ _ := by rw [← mul_assoc (2*t)]; exact Nat.mul_le_mul_right _ hbudget
    rcases (primes P).card.eq_zero_or_pos with hz|hz
    · simp [hz]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hz) (by positivity),one_mul,mul_comm]
    exact_mod_cast hn
  · intro p b hb F hF u hu
    have hp : p.val ∉ E := fun he => hb (by simp [bad, he])
    exact h _ p.property hp b F hF u hu (hall _ p.property b F hF u hu)

end Chowla.LocalLift.Problem
end
end

-- Chowla.Minimax.Branches
/-! # Gathering all the branches in a single step

The prime exception cost and the list of children are both multiplied
by the number of possible rational subgroups. The quotient contributes
one more child, and does not add any prime exceptions.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 Real
open scoped Classical

namespace Chowla.Minimax
open LocalLift Law

universe u
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : Problem.{u}} {P N T c M : ℕ} {gap p : ℝ} {A : Problem.{u} → Prop}

def subgroupBudget (p : ℝ) : ℕ := ⌊exp ((p+4)^4)⌋₊

theorem subgroupBudget_le (p : ℝ) : (subgroupBudget p : ℝ) ≤ exp ((p+4)^4) :=
  Nat.floor_le (exp_pos _).le

theorem subgroup_branches (B : RationalFilteredNilmanifold L s d) (v : L)
    (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) (R : LieSubalgebra ℚ L → D.Case)
    (h : ∀ K, StepDrop.Small B K p → v ∉ K → D.Branch P N gap T c M A (R K)) :
    D.Branch P N gap T (subgroupBudget p * c) (subgroupBudget p * M) A
      (fun q b F u => ∃ K, StepDrop.Small B K p ∧ v ∉ K ∧ R K q b F u) := by
  obtain ⟨S,hS,hmem⟩ := subgroups B v hp hd
  have hcard : Fintype.card S ≤ subgroupBudget p := by
    rw [Fintype.card_coe]
    exact Nat.le_floor hS
  obtain ⟨E,hE,he,U,hU,hA,ht⟩ :=
    Problem.Branch.collect (fun K : S => R K.val) (fun K => by
      obtain ⟨hs,hv⟩ := (hmem K.val).mp K.property
      exact h K.val hs hv)
  refine ⟨E,hE,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)),
    U,hU.trans (Nat.mul_le_mul_right _ hcard),hA,?_⟩
  rintro q hq hqe b F hF u hu ⟨K,hs,hv,hr⟩
  exact ht q hq hqe b F hF u hu ⟨⟨K,(hmem K).mpr ⟨hs,hv⟩⟩,hr⟩

theorem real_step {t : ℝ} {R : D.Case} (h : D.Branch P N gap T c M A R)
    (ht : 0 < t) (hT : 0 < T) (he : 2*t*c ≤ T)
    (hall : ∀ q ∈ primes P, ∀ (b : Fin q) F, D.allowed F →
      ∀ u ∈ D.localLifts q b, R q b F u) :
    D.Step (primes P) N gap (1 / (2*t)) M A := by
  obtain ⟨E,_,hn,U,hU,hA,h⟩ := h
  refine ⟨Problem.bad (primes P) E, ?_, U, hU, hA, ?_⟩
  · refine (Problem.fraction_bad ..).trans ?_
    rcases (primes P).card.eq_zero_or_pos with hz|hz
    · simp [hz,ht.le]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hz) (by positivity),one_mul,mul_comm]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < T by positivity)
    calc
      _ = 2*t*(T*E.card) := by ring
      _ ≤ 2*t*(c*(primes P).card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
      _ ≤ _ := by rw [← mul_assoc (2*t)]; exact mul_le_mul_of_nonneg_right he (by positivity)
  · intro q b hb F hF u hu
    have hne : q.val ∉ E := fun hin => hb (by simp [Problem.bad, hin])
    exact h _ q.property hne b F hF u hu (hall _ q.property b F hF u hu)

theorem subgroup_step (B : RationalFilteredNilmanifold L s d) (v : L)
    (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) {R₀ : D.Case} (R : LieSubalgebra ℚ L → D.Case)
    (hq : D.Branch P N gap T 0 1 A R₀)
    (h : ∀ K, StepDrop.Small B K p → v ∉ K → D.Branch P N gap T c M A (R K))
    {t : ℝ} (ht : 0 < t) (hT : 0 < T) (he : 2*t*((subgroupBudget p:ℝ) * c) ≤ T)
    (hall : ∀ q ∈ primes P, ∀ (b : Fin q) F, D.allowed F →
      ∀ u ∈ D.localLifts q b, R₀ q b F u ∨
        ∃ K, StepDrop.Small B K p ∧ v ∉ K ∧ R K q b F u) :
    D.Step (primes P) N gap (1 / (2 * (t:ℝ))) (1 + subgroupBudget p * M) A := by
  have hb := hq.pair (subgroup_branches B v hp hd R h)
  rw [zero_add] at hb
  exact real_step hb ht hT (by simpa only [Nat.cast_mul] using he) hall

end Chowla.Minimax
end
end

-- Chowla.LocalLift.Adjustment
/-! # Adjusting the projected factors

The middle factor is moved by elements of the subgroup on its two sides.
The lifts of the residual pair do not have to be homomorphic in the pair.
-/

noncomputable section
noncomputable section

namespace Chowla.LocalLift
open Transport (Bound rem)

variable {G J K : Type*} [Group G] [Group J] [Group K]
  {π : J →* G} {ι : K →* J} {loc new : Bound J} {res : Bound G}

/-- Left and right discrepancies have lifts with the requisite bounds
on the corrected outer pair. -/
def Adjusts (π : J →* G) (ι : K →* J) (loc : Bound J) (res : Bound G)
    (new : Bound J) : Prop :=
  ∀ a r, loc a r → ∀ x ∈ (π.comp ι).range, ∀ y ∈ (π.comp ι).range,
    res x y → ∃ u v, π (ι u) = x ∧ π (ι v) = y ∧
      new (a * ι u) ((ι v)⁻¹ * r)

lemma adjusts_of_lift (bound : Bound K)
    (lift : ∀ x ∈ (π.comp ι).range, ∀ y ∈ (π.comp ι).range, res x y →
      ∃ u v, π (ι u) = x ∧ π (ι v) = y ∧ bound u v)
    (combine : ∀ a r, loc a r → ∀ u v, bound u v → new (a * ι u) ((ι v)⁻¹ * r)) :
    Adjusts π ι loc res new := by
  intro a r h x hx y hy hb
  obtain ⟨u,v,hu,hv,hb⟩ := lift x hx y hy hb
  exact ⟨u,v,hu,hv,combine _ _ h _ _ hb⟩

theorem remainder_mem (π : J →* G) (ι : K →* J)
    {a r : J} {k : K} {z : G} (h : π (a * ι k * r) = z) :
    rem z (π a,π r) ∈ (π.comp ι).range := by
  refine ⟨k,?_⟩
  rw [← h]
  simp [rem, mul_assoc]

theorem Adjusts.matching (adj : Adjusts π ι loc res new)
    {a r : J} {k : K} {g : G} {l : G →* G} {z : G × G}
    (h : π (a * ι k * r) = l g) (ha : loc a r)
    (hx : (π a)⁻¹ * l z.1 ∈ (π.comp ι).range)
    (hy : π r * (l z.2)⁻¹ ∈ (π.comp ι).range)
    (hr : res ((π a)⁻¹ * l z.1) (π r * (l z.2)⁻¹)) :
    ∃ (a' : J) (k' : K) (r' : J), new a' r' ∧
      π a' = l z.1 ∧ π (ι k') = l (rem g z) ∧ π r' = l z.2 ∧
      a' * ι k' * r' = a * ι k * r := by
  obtain ⟨u,v,hu,hv,hnew⟩ := adj a r ha _ hx _ hy hr
  refine ⟨a * ι u,u⁻¹ * k * v,(ι v)⁻¹ * r,hnew,?_,?_,?_,?_⟩
  · rw [map_mul,hu]; group
  · simp only [rem,map_mul,map_inv,hu,hv]
    rw [← h,map_mul,map_mul]
    group
  · rw [map_mul,map_inv,hv]; group
  · rw [map_mul,map_mul,map_inv]
    group

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Factor
/-! # From finite transport in the base to finite children upstairs

The branch here is associated to one possible subgroup. The control
of its projected factorization builds a fixed list of global pairs.
Each global pair can then use an independent list of lattice children.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift.Orbit
open Transport (Action Bound Controlled rem)
open Law (primes)

universe u
variable {G J K : Type*} {X Y : Type u}
  [Group G] [Group J] [Group K]
  {N Q P T c m W : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {ι : K →* J} {A : Problem.{u} → Prop}
  {loc new : Bound J} {base out res : Bound G}

/-- The subgroup `ι` and the local size bound are specified before
the local test is chosen. Any witness of factorization can be used. -/
def factors (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (ι : K →* J) (loc : Bound J) : (D.problem L g N Q).Case :=
  fun p b _F u => ∃ a k r, loc a r ∧ D.π (a * ι k * r) = L p b g ∧
    D.read (a * ι k * r) = u

/-- Each fixed pair `z` has at most `W` children. The index of the
chosen child can depend on every part of the corrected factorization. -/
def Children (D : Orbit G J X) (L : Action G) (g : G) (N Q P : ℕ)
    (ι : K →* J) (new : Bound J) (ε : ℝ) (W : ℕ) (A : Problem.{u} → Prop)
    (z : G × G) : Prop :=
  ∃ S : Finset Problem.{u}, S.card ≤ W ∧ (∀ D' ∈ S, A D') ∧
    ∀ p ∈ primes P, ∀ (b : Fin p) (a : J) (k : K) (r : J), new a r →
      D.π a = L p b z.1 → D.π (ι k) = L p b (rem g z) → D.π r = L p b z.2 →
      ∀ F, LocalSieve.Allowed N Q D.d F →
        ∃ D' ∈ S, (D.problem L g N Q).Transfer D' N b F (D.read (a * ι k * r)) ε

theorem factor_branch
    (co : Controlled L (D.π.comp ι).range base out res P T c m)
    (proj : ∀ a r, loc a r → base (D.π a) (D.π r))
    (adjust : Adjusts D.π ι loc res new)
    (children : ∀ z : G × G, out z.1 z.2 → rem g z ∈ (D.π.comp ι).range →
      D.Children L g N Q P ι new ε W A z) :
    (D.problem L g N Q).Branch P N ε T c (m * W) A (D.factors L g N Q ι loc) := by
  classical
  obtain ⟨E,hE,he,S,hS,hout,h⟩ := co g
  have hkids (z : S) := children z (hout z z.property).1 (hout z z.property).2
  unfold Children at hkids
  choose R hR hA hkids using hkids
  refine ⟨E,hE,he,univ.biUnion R,?_,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : S, W := sum_le_sum fun z _ => hR z
      _ = S.card * W := by simp
      _ ≤ m * W := Nat.mul_le_mul_right _ hS
  · intro D' hD'
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hD'
    exact hA z _ hz
  · rintro p hp hpe b F hF u hu ⟨a,k,r,har,he,rfl⟩
    obtain ⟨z,hz,hx,hy,hr⟩ := h p hp hpe b _ _ (proj a r har) (remainder_mem D.π ι he)
    obtain ⟨a',k',r',har',ha',hk',hr',he'⟩ := adjust.matching he har hx hy hr
    obtain ⟨D',hD',ht⟩ := hkids ⟨z,hz⟩ p hp b a' k' r' har' ha' hk' hr' F hF
    exact ⟨D',mem_biUnion.mpr ⟨⟨z,hz⟩,mem_univ _,hD'⟩,by rw [← he']; exact ht⟩

end Chowla.LocalLift.Orbit
end
end

-- Chowla.LocalLift.Central
/-! # Passing through a central quotient

The only averaging property used for the global comparison is that a
single constant translate dominates the averaged test along a fixed
global trajectory. The chosen translate may depend on that trajectory.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift
open scoped BigOperators
open LocalSieve
open Transport (Action)
open Minimax (length)

universe u
variable {G J J' : Type*} {X Y : Type u}
  [Group G] [Group J] [Group J']
  {N Q K p M : ℕ} {g : G} {L : Action G} {b : Fin p} {ε : ℝ}

namespace Orbit

variable {D : Orbit G J X} {D' : Orbit G J' Y}

structure Central (D : Orbit G J X) (D' : Orbit G J' Y) (M : ℕ) where
  map : J →* J'
  onto : Function.Surjective map
  proj : ∀ h, D'.π (map h) = D.π h
  q : X → Y
  agrees : ∀ h n, D'.read (map h) n = q (D.read h n)
  metric : QuotientMetric M D.d D'.d q

theorem Central.transfer (c : Central D D' M) (hk : Q * (M+1) ≤ K)
    (F A : ℕ → X → ℂ) (hA : Allowed N Q D.d A)
    (invariant : ∀ n < N, ∀ x y, c.q x = c.q y → A n x = A n y)
    (translate : ∀ u, D.π u = g → ∃ v, D.π v = g ∧ overall N A (D.read u) ≤ overall N F (D.read v))
    (h : J) (hh : D.π h = L p b g)
    (hgap : along N b F (D.read h) ≤ along N b A (D.read h) + ε) :
    (D.problem L g N Q).Transfer (D'.problem L g N K) N b F (D.read h) ε := by
  classical
  have hq : Function.Surjective c.q := by
    intro x
    obtain ⟨a,_,ha,_,_⟩ := c.metric x x 1 zero_lt_one
    exact ⟨a,ha⟩
  let G' := fun n y => A n (Function.surjInv hq y)
  have he : ∀ n < N, ∀ x, G' n (c.q x) = A n x :=
    fun n hn x => invariant n hn _ _ (Function.surjInv_eq hq _)
  have hag (n : ℕ) (hn : n < N) (u : J) (i : ℕ) :
      G' n (D'.read (c.map u) i) = A n (D.read u i) := by
    rw [c.agrees]
    exact he n hn _
  refine ⟨G',quotient c.q G' hA he c.metric D'.nonneg hk,
    D'.read (c.map h),⟨c.map h,(c.proj h).trans hh,rfl⟩,?_,?_⟩
  · refine hgap.trans_eq (congrArg (· + ε) ?_)
    exact expect_congr rfl fun i hi =>
      congrArg Complex.re (hag _ (Minimax.lt_length.mp (mem_range.mp hi)) h i).symm
  · rintro a ha - ⟨u',hu',rfl⟩
    obtain ⟨u,rfl⟩ := c.onto u'
    obtain ⟨v,hv,hle⟩ := translate u ((c.proj u).symm.trans hu')
    refine (le_of_eq ?_).trans (hle.trans (ha (D.read v) ⟨v,hv,rfl⟩))
    exact expect_congr rfl fun n hn => congrArg Complex.re (hag n (mem_range.mp hn) u n)

end Orbit
end Chowla.LocalLift
end
end
