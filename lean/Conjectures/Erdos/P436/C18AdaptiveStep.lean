import Mathlib
import Conjectures.Erdos.P436.C15Mellin
import Conjectures.Erdos.P436.C17Horizontal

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

-- Chowla.PeriodicTwists.Classes
/-! # Dividing a family of intervals by the common divisor of a residue
and its modulus

Every class, including residue zero, is reduced to a unit class. Scaling
the windows preserves their order connectivity and pairwise disjointness.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {X : ℝ} {g q : ℕ}

/-- Keep just the multiples of g and then divide them by g. -/
def scaled (g : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (D.filter (g ∣ ·)).image (· / g)

theorem mem_scaled (hg : 0 < g) (D : Finset ℕ) (n : ℕ) :
    n ∈ scaled g D ↔ g*n ∈ D := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hd,hdv⟩ := mem_filter.mp hm
    rwa [Nat.mul_div_cancel' hdv]
  · intro h
    exact mem_image.mpr ⟨g*n,mem_filter.mpr ⟨h,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hg⟩

theorem scaled_windows (hg : 0 < g) (h : Windows A B X) :
    Windows A (fun i => scaled g (B i)) (X/g) where
  disjoint := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun n hn hm => disjoint_left.mp (h.disjoint i hi j hj hij)
      ((mem_scaled hg _ n).mp hn) ((mem_scaled hg _ n).mp hm)
  convex := by
    intro i hi
    constructor
    intro a ha b hb n hn
    apply (mem_scaled hg _ n).mpr
    exact (h.convex i hi).out ((mem_scaled hg _ a).mp ha) ((mem_scaled hg _ b).mp hb)
      ⟨Nat.mul_le_mul_left _ hn.1,Nat.mul_le_mul_left _ hn.2⟩
  bounds := by
    intro i hi n hn
    obtain ⟨hl,hu⟩ := h.bounds i hi (g*n) ((mem_scaled hg _ n).mp hn)
    rw [Nat.cast_mul] at hl hu
    have hp : (0:ℝ) < g := Nat.cast_pos.mpr hg
    rw [div_le_iff₀' hp, ← mul_div_assoc, le_div_iff₀' hp]
    exact ⟨hl,hu⟩

def residueSum (D : Finset ℕ) (q a : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ D, if a ≡ n [MOD q] then f n else 0

theorem residue_scale (D : Finset ℕ) (hg : 0 < g) (m r : ℕ) (f : ℕ → ℂ) :
    residueSum D (g*m) (g*r) f =
      residueSum (scaled g D) m r (fun n => f (g*n)) := by
  rw [residueSum,residueSum,← sum_filter,← sum_filter]
  symm
  refine sum_bij (fun n _ => g*n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hd,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_scaled hg _ n).mp hd,he.mul_left' _⟩
  · intro n _ k _ h
    exact Nat.eq_of_mul_eq_mul_left hg h
  · intro n hn
    obtain ⟨hd,he⟩ := mem_filter.mp hn
    have hv := (he.dvd_iff (dvd_mul_right g m)).mp (dvd_mul_right g r)
    obtain ⟨k,rfl⟩ := hv
    exact ⟨k,mem_filter.mpr ⟨(mem_scaled hg _ k).mpr hd,he.mul_left_cancel' hg.ne'⟩,rfl⟩

theorem reduced_class (hq : 0 < q) (a : ℕ) :
    ∃ g m r : ℕ, 0 < g ∧ g ≤ q ∧ 0 < m ∧ m ≤ q ∧ Nat.Coprime r m ∧
      q = g*m ∧ a = g*r := by
  let g := a.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have he : g * (q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨g,q/g,a/g,hg,Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _),?_,
    Nat.div_le_self _ _,Nat.coprime_div_gcd_div_gcd hg,he.symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
  omega

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Characters
/-! # Uniform bounds for a fixed reduced residue

Multiply by the number of characters before taking absolute values.
After summing over all blocks, orthogonality costs no factor of the
modulus or of the number of characters. -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {m r : ℕ} [NeZero m] {f : ℕ → ℂ} {R : ℝ}

theorem character_expansion (D : Finset ℕ) (hr : Nat.Coprime r m) (f : ℕ → ℂ) :
    (m.totient:ℂ) * residueSum D m r f =
      ∑ χ : DirichletCharacter ℂ m, χ (r:ZMod m)⁻¹ * ∑ n ∈ D, f n * χ n := by
  have hu := (ZMod.isUnit_iff_coprime r m).mpr hr
  unfold residueSum
  simp only [mul_sum]
  rw [sum_comm (t := D)]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = (if (r:ZMod m) = (n:ZMod m) then (m.totient:ℂ) else 0) * f n := by
      simp only [ZMod.natCast_eq_natCast_iff]
      split <;> simp
    _ = _ := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, sum_mul]
      exact sum_congr rfl fun χ _ => by ring

theorem residue_norm_sum_le (hr : Nat.Coprime r m)
    (hχ : ∀ χ : DirichletCharacter ℂ m,
      ∑ i ∈ A, ‖∑ n ∈ B i, f n * χ n‖ ≤ R) :
    ∑ i ∈ A, ‖residueSum (B i) m r f‖ ≤ R := by
  have hφ : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  have hc : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ A, ∑ χ : DirichletCharacter ℂ m, ‖∑ n ∈ B i, f n * χ n‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [← Complex.norm_natCast, ← norm_mul, character_expansion _ hr]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ ∑ _χ : DirichletCharacter ℂ m, R := by
      rw [sum_comm]
      exact sum_le_sum fun χ _ => hχ χ
    _ = _ := by rw [sum_const,card_univ,hc,nsmul_eq_mul]

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Periods
/-! # Summing over the possible periods and residues

The selected period and even the multiplier may depend arbitrarily on
the individual interval. All choices are dominated by a single finite
sum of absolute values of residue class sums. -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {K R : ℝ} {q : ℕ} {ψ : ℕ → ℂ} {f : ℕ → ℂ}

theorem periodic_sum (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) :
    (∑ n ∈ D, f n * ψ n) = ∑ a ∈ range q, residueSum D q a f * ψ a := by
  simp only [residueSum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := range q)]
  refine sum_congr rfl fun n _ => ?_
  have ha (a : ℕ) (h : a ∈ range q) : a ≡ n [MOD q] ↔ n % q = a := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp h),eq_comm]
  symm
  calc
    _ = ∑ a ∈ range q, if n % q = a then f n * ψ a else 0 := by
      refine sum_congr rfl fun a h => ?_
      simp only [ha _ h]
    _ = _ := by rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt n hq)), hψ.map_mod_nat]

theorem periodic_sum_le (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) (hb : ∀ n, ‖ψ n‖ ≤ 1) :
    ‖∑ n ∈ D, f n * ψ n‖ ≤ ∑ a ∈ range q, ‖residueSum D q a f‖ := by
  rw [periodic_sum D f hq hψ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb a)

theorem aggregate_periods (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hclass : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ K → ∀ a : ℕ,
      ∑ i ∈ A, ‖residueSum (B i) q a f‖ ≤ R)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, f n * ψ i n‖ ≤ R*K^2 := by
  let M := ⌊K⌋₊
  let J := Icc 1 M
  let F (i : ι) (q a : ℕ) := ‖residueSum (B i) q a f‖
  have hj (i : ι) (hi : i ∈ A) : q i ∈ J :=
    mem_Icc.mpr ⟨(hq i hi).1, Nat.le_floor (hq i hi).2⟩
  calc
    _ ≤ ∑ i ∈ A, ∑ r ∈ J, ∑ a ∈ range M, F i r a := by
      refine sum_le_sum fun i hi => ?_
      refine (periodic_sum_le _ _ (hq i hi).1 (hψ i hi) (hb i hi)).trans ?_
      have hn (r a : ℕ) : 0 ≤ F i r a := norm_nonneg _
      exact (sum_le_sum_of_subset_of_nonneg (range_mono (mem_Icc.mp (hj i hi)).2)
        (fun a _ _ => hn (q i) a)).trans (single_le_sum
          (fun r _ => sum_nonneg fun a _ => hn r a) (hj i hi))
    _ ≤ ∑ _r ∈ J, ∑ _a ∈ range M, R := by
      rw [sum_comm]
      refine sum_le_sum fun r hr => ?_
      rw [sum_comm]
      exact sum_le_sum fun a _ => hclass r (mem_Icc.mp hr).1
        ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le hK)) a
    _ = R * (M:ℝ)^2 := by
      have hc : J.card = M := by rw [show J = Icc 1 M from rfl,Nat.card_Icc]; omega
      rw [sum_const,sum_const,hc,card_range,nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hK) _) hR

end Chowla.PeriodicTwists
end
end

-- Chowla.AdaptiveStep.Polynomial
/-! # Exact polynomial lift to the refiltered Lie algebra

The graded layer in degree zero may be larger than the chosen subalgebra.
The constant coefficient vanishes by normalization. All other coefficients
therefore lie in the image of the realified inclusion. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (W : LieSubalgebra ℚ F.AssociatedGraded)

abbrev piece (j : ℕ) : Submodule ℝ (ℝ ⊗[ℚ] L) :=
  (F.gradedRefiltrationLayer W j).baseChange ℝ

abbrev inc := (F.gradedRefiltrationSubalgebra W).incl

variable (G : NilpotentLieFiltration (F.gradedRefiltrationSubalgebra W) s)

theorem filtered (hG : G = F.gradedRefiltration W) :
    Filtered G F (inc F W).toLinearMap := by
  subst G
  exact fun j _ hx => F.gradedRefiltrationLayer_le W j hx

theorem mem_layer (hG : G = F.gradedRefiltration W) (j : ℕ)
    (x : ℝ ⊗[ℚ] F.gradedRefiltrationSubalgebra W) :
    x ∈ G.realification.layer j ↔ realificationLieHom (inc F W) x ∈ piece F W j := by
  subst G
  change x ∈ ((F.gradedRefiltrationLayer W j).comap
    (inc F W).toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  rfl

abbrev coords (b : PolyGroup F.realification) :=
  (b.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

theorem in_image (b : PolyGroup F.realification) (h₀ : coefficients (coords F b) 0 = 0)
    (hb : ∀ α, coefficients (coords F b) α ∈ piece F W (Finsupp.weight wt α))
    (α : Unit →₀ ℕ) :
    ∃ y, realificationLieHom (inc F W) y = coefficients (coords F b) α := by
  change coefficients (coords F b) α ∈ realificationLieSubalgebra
    (F.gradedRefiltrationSubalgebra W)
  by_cases h : α = 0
  · rw [h,h₀]
    exact Submodule.zero_mem (piece F W 1)
  have hne : α () ≠ 0 := fun he => h (by apply Finsupp.ext; intro i; cases i; exact he)
  have hpos : 1 ≤ Finsupp.weight wt α := Finsupp.le_weight_of_ne_zero' wt hne
  exact Submodule.baseChange_mono ℝ (F.gradedRefiltrationLayer_antitone W hpos) (hb α)

/-- The inclusion sends the lifted polynomial back to the specified
middle factor as an exact identity in the polynomial group. -/
theorem polynomial_lift (hG : G = F.gradedRefiltration W)
    (b : PolyGroup F.realification) (h₀ : coefficients (coords F b) 0 = 0)
    (hb : ∀ α, coefficients (coords F b) α ∈ piece F W (Finsupp.weight wt α)) :
    ∃ Y : PolyGroup G.realification,
      push G F (inc F W) (filtered F W G hG) Y = b := by
  let f := (realificationLieHom (inc F W)).toLinearMap
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (realificationLieHom_incl_injective _))
  let y := VectorPolynomial.map (g.restrictScalars ℚ) (coords F b)
  have he (α : Unit →₀ ℕ) :
      realificationLieHom (inc F W) (coefficients y α) = coefficients (coords F b) α := by
    rw [show y = VectorPolynomial.map (g.restrictScalars ℚ) (coords F b) from rfl,
      coefficients_map]
    change f (g (coefficients (coords F b) α)) = _
    obtain ⟨u,hu⟩ := in_image F W b h₀ hb α
    rw [← hu]
    exact congrArg f (LinearMap.congr_fun hg u)
  have hy : G.realification.Adapted wt y := by
    apply (G.realification.adapted_iff_coefficients wt y).mpr
    intro α
    rw [mem_layer F W G hG, he]
    exact hb α
  let Y : PolyGroup G.realification := ⟨⟨y,(G.realification.adapted_iff_coefficients wt y).mp hy⟩⟩
  refine ⟨Y, ?_⟩
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [push_coeff]
  exact he α

end Chowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Assembly
/-! # Assemble the model for the middle factor

A rational complexity bound on the embedding suffices. It is unnecessary
to put a second topology on the realified subgroup at this stage. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem assemble (T : D.Niltest wt) {H p : ℝ}
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ} (E : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s+1) e)
    (hE : E.filtration = D.filtration.gradedRefiltration W)
    (hc : E.GeometryComplexityLE p)
    (hb : MatrixBound E D (inc D.filtration W).toLinearMap p)
    (hinv : ∀ z : D.RealGroup, z.coord ∈ piece D.filtration W (s+1) →
      ∀ x : D.Space, T.observable (z • x) = T.observable x)
    (X b Z : PolyGroup D.filtration.realification)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (houter : Outer D H p X Z)
    (h₀ : coefficients (coords D.filtration b) 0 = 0)
    (hpiece : ∀ α, coefficients (coords D.filtration b) α ∈
      piece D.filtration W (Finsupp.weight wt α))
    (he : X*b*Z*D.filtration.realification.adaptedConstantGroupHom wt κ = traj D T) :
    Nonempty (Refilter D T H p) := by
  obtain ⟨Y,hY⟩ := polynomial_lift D.filtration W E.filtration hE b h₀ hpiece
  refine ⟨{
    M := D.filtration.gradedRefiltrationSubalgebra W
    e := e
    E := E
    cost := hc
    φ := inc D.filtration W
    filtered := filtered D.filtration W E.filtration hE
    inj := realificationLieHom_incl_injective _
    embedding := hb
    invariant := ?_
    Y := Y
    X := X
    Z := Z
    κ := κ
    lattice := hκ
    outer := houter
    exactness := ?_ }⟩
  · intro z hz
    exact hinv (groupMap D E.filtration (inc D.filtration W) z)
      ((mem_layer D.filtration W E.filtration hE (s+1) z.coord).mp hz)
  · rw [hY]
    exact he

end Chowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Statement
/-! # Quantitative refiltration for one biased vertical nilsequence -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

def Refiltration (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (η : L →ₗ[ℚ] ℚ) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p →
    (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
    (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup (s+1) → ∀ x,
      T.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          T.observable x) →
    Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ n →
    Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox 0 (fun _ : Unit => n), T.eval x‖ →
    Nonempty (Refilter D T H ((p+C)^C))

end Chowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Inputs
/-
The two statements below specialize OpenAI, math/lean at
0a7d702ba75db81ba09de7600adeefcd637588c1. Apache-2.0.
-/

/-! # The normalized family and the rational subgroup model

Isolate the two quantitative inputs to let the dimension-independent
cost calculation use only their statements. The index sets lie in
universe zero. The Lie algebra can have arbitrary universe. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop
open Module NilpotentLieFiltration
universe u

def Factorization (s : ℕ) : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J : Type} {L : Type u} [Fintype σ] [DecidableEq σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (T0 : D.Niltest (fun _ : σ => 1)) (T : J → D.Niltest (fun _ : σ => 1))
      (_hOrbit : ∀ j, (T j).orbit = T0.orbit) (eta : J → L →ₗ[ℚ] ℚ)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, (T j).ComplexityLE p) →
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ p) →
      (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        (T j).observable (z • x) =
          CircleFourier.character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (T j).observable x) →
      ∀ (origin : J → σ → ℤ) (lengths : J → σ → ℕ), (∀ j i, 0 < lengths j i) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j), (T j).eval x‖) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      (∀ j i, Real.exp (-p) * A i ≤ lengths j i) →
      let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
        ⟨⟨T0.orbit.log, T0.orbit.property⟩⟩
      ∃ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (v : Fin d → D.filtration.AssociatedGraded) (m : ℕ) (κ : D.RealGroup)
        (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w W.toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤
          (p + C) ^ C) ∧
        (∀ j x, x ∈ piece D.filtration W s → realifyFunctional (eta j) x = 0) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ κ ∈ D.realLattice ∧
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          piece D.filtration W (Finsupp.weight (fun _ => 1) α)) ∧
        (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
          realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra W))

def Models : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type u} {κ : Type} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]
      {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) s
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ (p + C) ^ C

end Chowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Reduction
/-! # Quantitative reduction to one refiltered nilsequence

The factorization theorem is used with one variable and one observable.
The top subspace of the resulting rational model acts trivially on the
observable, because it lies in the kernel of the vertical frequency. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem invariance (T : D.Niltest wt)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (η : L →ₗ[ℚ] ℚ)
    (hvert : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup (s+1) →
      ∀ x, T.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          T.observable x)
    (hη : ∀ x ∈ piece D.filtration W (s+1), realifyFunctional η x = 0) :
    ∀ z : D.RealGroup, z.coord ∈ piece D.filtration W (s+1) →
      ∀ x : D.Space, T.observable (z • x) = T.observable x := by
  intro z hz x
  have hm : z ∈ D.filtration.realification.subgroup (s+1) :=
    Submodule.baseChange_mono ℝ (D.filtration.gradedRefiltrationLayer_le W (s+1)) hz
  rw [hvert z hm x, hη z.coord hz, AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

theorem refilter_of_inputs (hfactor : Factorization.{u} (s+1)) (hmodel : Models.{u}) :
    ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C := by
  obtain ⟨a,ha,hfactor⟩ := hfactor
  obtain ⟨b,hb,hmodel⟩ := hmodel
  obtain ⟨C,hC,hbound⟩ := compose a b
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T η n p H hp hT hη hvert hH hn hbias
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hH' : 0 < H := (Real.exp_pos _).trans_le hH
  have hn' : 0 < n := by
    exact_mod_cast (mul_pos (Real.exp_pos _) hH').trans_le hn
  let q := (p+a)^a
  have hpq : p ≤ q := growth ha hp'
  have hq := hp'.trans hpq
  have hc := hbound p hp'
  have hqC : q ≤ (p+C)^C := (growth hb hq).trans hc
  have hside : Real.exp q ≤ H := (Real.exp_le_exp.mpr hqC).trans hH
  have hone : (Fintype.card Unit : ℝ) ≤ p := by simpa using hp
  obtain ⟨W,v,m,κ,X,Y,Z,hv,_,hheight,hzero,hm,hm',hκ,he,hX,hZ,hY₀,_,hY,_⟩ :=
    hfactor D w hw T (fun _ : Unit => T) (fun _ => rfl) (fun _ => η)
      p hp' hT.1 hone hone (fun _ => hT) (fun _ => hη) (fun _ => hvert)
      (fun _ => 0) (fun _ _ => n) (fun _ _ => hn') (fun _ => hbias)
      (fun _ => H) (fun _ => hside) (fun _ _ => hn)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ q := by
    simpa only [Fintype.card_fin] using hT.1.1.trans hpq
  obtain ⟨E,hE,_,hcost,hemb⟩ := hmodel D w hw W v hv hq (hT.1.mono D hpq) hd hheight
  have houter : Outer D H q X Z := ⟨hX,m,hm,hm',hZ⟩
  exact assemble D T W E hE (hcost.mono E hc) (fun i j => (hemb i j).trans hc)
    (invariance D T W η hvert (hzero ())) X Y Z κ hκ (houter.mono D hH' hqC)
    hY₀ hY he

end Chowla.AdaptiveStep
end

-- Chowla.Horizontal.Metric
/-! # Metric control on the horizontal line and the kernel quotient -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module Real
open scoped TensorProduct NNReal
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {U : L} {p : ℝ}

theorem line_sub (F : NilpotentLieFiltration L s) (U : L) (x y : ℝ) :
    line F U x * (line F U y)⁻¹ = line F U (x-y) := by
  apply NilpotentLieBCHGroup.ext
  rw [coord_mul,coord_inv,line_coord,line_coord,line_coord,
    lieBCH_eq_add_of_lie_eq_zero F.realification.lowerCentralSeries_eq_bot]
  · rw [sub_smul,sub_eq_add_neg]
  · rw [lie_neg,smul_lie,lie_smul,lie_self,smul_zero,smul_zero,neg_zero]

theorem line_bound (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x : ℝ) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (line D.filtration U x).coord i| ≤ |x| * exp (p+1) := by
  have h := (hu i).abs_real_le.trans (ceil_exp_le_exp_add_one hp)
  rw [line_coord,map_smul,Finsupp.smul_apply,smul_eq_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa [Basis.baseChange_repr_tmul,Rat.smul_def] using h

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem line_dist (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x y : ℝ) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    dist (line D.filtration U x) (line D.filtration U y) ≤
      (d+1)* (|x-y| * exp (p+1)) := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  apply (dist_le_coordinateL2Norm_mul_inv (D.basis.baseChange ℝ) _ _).trans
  rw [line_sub]
  simpa only [Fintype.card_fin] using
    (coordinateL2Norm_le_card_bound
      (basisHomeomorph (D.basis.baseChange ℝ) (line D.filtration U (x-y)))
      (by positivity : 0 ≤ |x-y| * exp (p+1)) (line_bound hp hu (x-y)))

theorem line_observable {T : D.Niltest wt} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x y : ℝ) (g : D.RealGroup) :
    ‖T.observable (QuotientGroup.mk (line D.filtration U x * g)) -
      T.observable (QuotientGroup.mk (line D.filtration U y * g))‖ ≤
      exp (3*(p+1)) * |x-y| := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  let := D.metricSpace
  let z : D.Space := QuotientGroup.mk g
  have h₁ := (quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ)
    D.realLattice D.realLattice_closed_discrete.1 z).dist_le_mul
      (line D.filtration U x) (line D.filtration U y)
  rw [NNReal.coe_one,one_mul] at h₁
  have h₂ := T.lipschitz.dist_le_mul (line D.filtration U x • z) (line D.filtration U y • z)
  rw [dist_eq_norm] at h₂
  have hl : (T.lipBound:ℝ) ≤ exp (p+1) := by
    have ht := Niltest.observable_budget hT
    exact (by linarith [T.normBound.coe_nonneg] : (T.lipBound:ℝ) ≤ exp p).trans
      (exp_le_exp.mpr (by linarith))
  have hd : (d:ℝ)+1 ≤ exp (p+1) := by linarith [hT.1.1,Real.add_one_le_exp (p+1)]
  refine h₂.trans ((mul_le_mul hl (h₁.trans (line_dist hp hu x y)) dist_nonneg
    (exp_pos _).le).trans ?_)
  calc
    _ ≤ exp (p+1) * (exp (p+1) * (|x-y| * exp (p+1))) := by gcongr
    _ = _ := by rw [show 3*(p+1) = (p+1)+(p+1)+(p+1) by ring]; simp only [exp_add]; ring

def PullBound (D : RationalFilteredNilmanifold L s d) (p : ℝ) (a : ℕ) : Prop :=
  ∀ g : D.RealGroup,
    (∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6*(p+1))) →
    letI := D.metricSpace
    ∃ C : ℝ≥0, (C:ℝ) ≤ exp ((8*(p+1)+a)^a) ∧
      LipschitzWith C (fun x : D.Space => g • x)

theorem pull_bound (s : ℕ) :
    ∃ a : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ), 0 ≤ p →
      D.GeometryComplexityLE p → PullBound D p a := by
  obtain ⟨a,_,hleft⟩ := exists_uniform_quotient_left_lipschitz_exp_bound s 1
  refine ⟨a,?_⟩
  intro L _ _ _ _ _ _ d D p hp hD
  have he : (Fintype.card (Fin d):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin]
    linarith [hD.1]
  have hH := (ceil_exp_le_exp_add_one hp).trans (exp_le_exp.mpr
    (show p+1 ≤ 8*(p+1) by linarith))
  obtain ⟨C,_,hC,hg⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    ⌈exp p⌉₊ (8*(p+1)) D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (by positivity) he hH (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  intro g hb
  exact ⟨C,hC,hg D.realLattice D.realLattice_closed_discrete.1 g
    (fun i => (hb i).trans (exp_le_exp.mpr (by rw [pow_one]; linarith)))⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem shift_bound (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    {c b : ℝ} (hc : |c| ≤ exp p) (hb : |b| ≤ exp (3*(p+1))) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (line D.filtration U (c+b)).coord i| ≤ exp (6*(p+1)) := by
  have he : exp p ≤ exp (3*(p+1)) := exp_le_exp.mpr (by linarith)
  have ha : |c+b| ≤ 2*exp (3*(p+1)) := by linarith [abs_add_le c b]
  have h2 : 2 ≤ exp (p+1) := by linarith [Real.add_one_le_exp (p+1)]
  calc
    _ ≤ |c+b| * exp (p+1) := line_bound hp hu _ _
    _ ≤ (exp (p+1) * exp (3*(p+1))) * exp (p+1) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact ha.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
    _ ≤ _ := by rw [← exp_add,← exp_add,exp_le_exp]; linarith

end Chowla.Horizontal
end

-- Chowla.Horizontal.Residue
/-! # The polynomial family on one common quotient

The horizontal component is split into an integral monomial polynomial
divided by m and one scalar error polynomial. The latter is independent
of the residue class.
-/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum
open Subdirect (realForm)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s d e u h k m A : ℕ} {χ : L →ₗ[ℚ] ℚ} {U : L}
  {F : NilpotentLieFiltration L s} {D : RationalFilteredNilmanifold L s d} {V : ℝ}

theorem residual (hU : χ U = 1) (g : F.realification.PolynomialOrbit wt)
    (R : ℕ → ℤ) (hm : 0 < m)
    (he : ∀ n ∈ Ico u (u+h), |(m:ℝ)*realForm χ (atN g n).coord - rightEval A R n| ≤ V) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s+A ∧
      (∀ n : ℕ, P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m) ∧
      ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V := by
  obtain ⟨r,hr,he'⟩ := right_log A R m 0 U
  have hf := degree_add (degree_mono g.degreeLE (Nat.le_add_right s A))
    (degree_mono hr (Nat.le_add_left A s))
  obtain ⟨P,hP,hp⟩ := scalar_log hf χ
  have hp' (n : ℕ) : P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m := by
    rw [hp,atN_coord,show valAt (g.log+r) n = valAt g.log n + valAt r n from map_add _ _ _,
      map_add,he',map_smul,Subdirect.realForm_tmul,hU]
    simp [sub_eq_add_neg]
  refine ⟨P,hP,hp',fun n hn => ?_⟩
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [hp',show realForm χ (atN g n).coord - rightEval A R n / m =
      ((m:ℝ)*realForm χ (atN g n).coord - rightEval A R n)/m by field_simp,
    abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  exact (div_le_self (abs_nonneg _) hm').trans (he n hn)

theorem class_orbit (hc : Subdirect.Horizontal χ)
    (E : RationalFilteredNilmanifold (kernel hc) s e)
    (hU : χ U = 1) (hu : (fun i => D.basis.repr U i) ∈ denominatorGrid k)
    (hk : 0 < k) (g : D.filtration.realification.PolynomialOrbit wt)
    (R : ℕ → ℤ) (hm : 0 < m)
    {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m)
    (b : ℕ) :
    let M := D.grid*k*m
    let E' := slowModel E (s*(s+A+1))
    ∃ c : ℝ, |c| ≤ M ∧ ∃ v : E'.filtration.realification.PolynomialOrbit wt,
      ∀ n : ℕ, n % M = b → (QuotientGroup.mk (atN g n) : D.Space) =
        QuotientGroup.mk (line D.filtration U (P.eval (n:ℝ) + c) *
          inclusion D.filtration hc E'.filtration (atN v n)) := by
  let M := D.grid*k*m
  let c := rep A R m M b
  obtain ⟨r,hr,he⟩ := right_log A R m c U
  have hM := Nat.mul_pos (Nat.mul_pos D.grid_pos hk) hm
  obtain ⟨v,hv⟩ := factor D.filtration hc E.filtration hU g (Nat.le_add_right s A)
    (degree_mono hr (Nat.le_add_left A s)) he
  refine ⟨c,rep_le A R hm hM b,v,fun n hn => ?_⟩
  have heq : P.eval (n:ℝ) + c = realForm χ (atN g n).coord + (c - rightEval A R n / m) := by
    rw [hP]
    ring
  have hb : line D.filtration U (c-rightEval A R n/m) ∈ D.realLattice := by
    obtain ⟨z,hz⟩ := rep_diff A R hm hn
    change rep A R m (D.grid*k*m) b - rightEval A R n/m = _ at hz
    exact (congrArg (line D.filtration U) hz).symm ▸ line_mem D hu z
  have hv' := hv n
  rw [heq]
  refine (QuotientGroup.mk_mul_of_mem (atN g n) hb).symm.trans ?_
  exact congrArg (fun z : D.RealGroup => (QuotientGroup.mk z : D.Space)) hv'.symm

end Chowla.Horizontal
end

-- Chowla.Subdirect.Form
/-! # The alternating form through the abelianization -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

/-- Linear section of the horizontal projection. -/
def lift (x : Fin F.k → ℚ) : L := ∑ i, x i • F.b (F.index i)

theorem index_ne_central (i : Fin F.k) : F.index i ≠ F.central :=
  fun h => i.isLt.ne (congrArg Fin.val h)

theorem index_injective : Function.Injective F.index :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin m => i.val) h)

theorem horizontal_lift (x : Fin F.k → ℚ) : F.horizontal (F.lift x) = x := by
  funext j
  change F.b.coord (F.index j) (F.lift x) = x j
  simp only [lift, map_sum, map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, F.index_injective.eq_iff, smul_eq_mul]
  simp

theorem vertical_lift (x : Fin F.k → ℚ) : F.vertical (F.lift x) = 0 := by
  simp [lift, vertical, F.index_ne_central]

theorem remainder_mem (x : L) : x - F.lift (F.horizontal x) ∈ comm L := by
  rw [← F.horizontal_kernel, LinearMap.mem_ker, map_sub, horizontal_lift, sub_self]

theorem bracket_right (x y : L) :
    F.vertical ⁅x,y⁆ = F.vertical ⁅x,F.lift (F.horizontal y)⁆ := by
  have h := F.vertical_on_layer (bracket_mem (n := 1) x (F.remainder_mem y))
  rw [lie_sub, map_sub, sub_eq_zero] at h
  exact h

theorem bracket_left (x y : L) :
    F.vertical ⁅x,y⁆ = F.vertical ⁅F.lift (F.horizontal x),y⁆ := by
  rw [← lie_skew x y, ← lie_skew (F.lift _) y, map_neg, map_neg, F.bracket_right y x]

/-- The rational array before the single common denominator is cleared. -/
def coeff (i j : Fin F.k) : ℚ := F.vertical ⁅F.b (F.index i), F.b (F.index j)⁆

theorem coeff_skew (i j : Fin F.k) : F.coeff i j = - F.coeff j i := by
  unfold coeff
  rw [← map_neg, lie_skew]

theorem coeff_formula (x y : L) :
    F.vertical ⁅x,y⁆ =
      ∑ j, (∑ i, F.coeff i j * F.horizontal x i) * F.horizontal y j := by
  rw [F.bracket_left x y, F.bracket_right _ y]
  simp only [lift, lie_sum, sum_lie, lie_smul, smul_lie, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_nonzero : ∃ i j, F.coeff i j ≠ 0 := by
  by_contra! hn
  have h : comm L ≤ LinearMap.ker F.vertical := by
    apply comm_le
    intro x y
    rw [LinearMap.mem_ker, F.coeff_formula]
    simp [hn]
  have he : F.vertical (F.b F.central) = 0 := h F.vertical_mem
  exact one_ne_zero (F.vertical_self.symm.trans he)

end Frame
end Chowla.Subdirect
end
end

-- Chowla.Ascent.RMS
/-! # Averaging conditional root mean square bounds -/

noncomputable section
noncomputable section
open Finset Chowla.Entropy
namespace Chowla.Ascent

theorem weighted_rms {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E) :
    √(∑ i, p i * x i) ≤ K * √(∑ i, p i * y i) + E := by
  have htri := sqrt_weighted_triangle hp (fun i => K * √(y i)) (fun _ => 0) (fun _ => -E)
  simp only [sub_neg_eq_add, sub_zero, zero_add, mul_pow, Real.sq_sqrt (hy _)] at htri
  have h₁ : (∑ i, p i * (K^2 * y i)) = K^2 * ∑ i, p i * y i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h₁, ← sum_mul, hn, one_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK,
    Real.sqrt_sq hE] at htri
  refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hp i))) htri
  exact (Real.sq_sqrt (hx i)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2)

theorem sqrt_add_four {x R : ℝ} (hx : 0 ≤ x) :
    √(x + 4 * √R) ≤ √x + 2 * √(√R) := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hx,
    mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith [show 0 ≤ 2 * √x * (2 * √(√R)) by positivity]

theorem weighted_rms_le {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E c R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E)
    (hc : 0 ≤ c) (havg : (∑ i, p i * y i) ≤ c + 4 * √R) :
    √(∑ i, p i * x i) ≤ K * (√c + 2 * √(√R)) + E :=
  (weighted_rms hp hn hx hy hK hE h).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt havg).trans
      (sqrt_add_four hc)) hK) le_rfl)

end Chowla.Ascent
end
end

-- Chowla.Terminal.Center
/-! # A bounded basis of the center and a line in the kernel of a frequency -/

noncomputable section

open OAI.Erdos3 Module Real Finset
open scoped BigOperators Classical
noncomputable section
namespace Chowla.Terminal.Center

variable {s d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

def adjoint (e : Basis (Fin d) ℚ L) : Matrix (Fin d × Fin d) (Fin d) ℚ :=
  Matrix.of fun jk i => lieStructureConstants e i jk.1 jk.2

theorem adjoint_apply (e : Basis (Fin d) ℚ L) (x : L) (j k : Fin d) :
    (adjoint e).mulVecLin (e.equivFun x) (j,k) = e.repr ⁅x,e j⁆ k := by
  rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  conv_rhs => rw [← e.sum_repr x, sum_lie, map_sum]
  simp only [adjoint,Matrix.of_apply,lieStructureConstants, Basis.equivFun_apply,
    smul_lie,map_smul,Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul,mul_comm]

theorem adjoint_ker (e : Basis (Fin d) ℚ L) (x : L) :
    e.equivFun x ∈ LinearMap.ker (adjoint e).mulVecLin ↔ ∀ y : L, ⁅x,y⁆ = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h y
    have he (j : Fin d) : ⁅x,e j⁆ = 0 := by
      apply e.repr.injective
      ext k
      rw [map_zero,← adjoint_apply,h]
      rfl
    rw [← e.sum_repr y, lie_sum]
    simp only [lie_smul,he,smul_zero,sum_const_zero]
  · intro h
    funext ⟨j,k⟩
    rw [adjoint_apply,h,map_zero]
    rfl

/-- The kernel of the adjoint representation is computed in the supplied
basis, so the bound is independent of the parameterization of the center. -/
theorem basis (D : RationalFilteredNilmanifold L s d) {p : ℝ} (hp : 1 ≤ p)
    (hD : D.GeometryComplexityLE p) :
    ∃ (r : ℕ) (v : Fin r → L), r ≤ d ∧ (∀ i (w : L), ⁅v i,w⁆ = 0) ∧
      (∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ (p+4)^14) ∧
      (∀ w : L, (∀ y : L, ⁅w,y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v)) ∧
      LinearIndependent ℚ v := by
  let e := D.basis
  let A := adjoint e
  let K := LinearMap.ker A.mulVecLin
  have hp' : 0 ≤ p := by linarith
  have h₁ : ∀ i j, RationalHeightLE (A i j) ⌈exp p⌉₊ :=
    fun i j => rationalHeightLE_ceil_exp (hD.2.2.1 j i.1 i.2)
  have h₂ : (Fintype.card (Fin d × Fin d) : ℝ) ≤ (p+1)^2 := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hD.1]) _
  have h₃ : (⌈exp p⌉₊ : ℝ) ≤ exp ((p+1)^2) :=
    (ceil_exp_le_exp_add_one hp').trans (exp_le_exp.mpr (by nlinarith))
  obtain ⟨b,hb⟩ := exists_rational_kernel_basis_exp_height A
    (one_le_ceil_exp p) h₁ (by positivity) h₂ h₃
  let f := e.equivFun.symm.toLinearMap.comp K.subtype
  have he (x : K) : e.equivFun (f x) = x.val := e.equivFun.apply_symm_apply _
  have hin : Function.Injective f := e.equivFun.symm.injective.comp K.subtype_injective
  refine ⟨Module.finrank ℚ K, f ∘ b, ?_, ?_, ?_, ?_, b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr hin)⟩

  · simpa only [Module.finrank_pi,Fintype.card_fin] using K.finrank_le
  · intro i
    apply (adjoint_ker e _).mp
    rw [Function.comp_apply,he]
    exact (b i).property
  · intro i j
    change rationalLogHeight (e.equivFun (f (b i)) j) ≤ _
    rw [he]
    refine ((rationalLogHeight_le_iff _ _).mpr (hb i j)).trans ?_
    rw [show 14 = 2*7 by decide, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  · intro w hw
    let x : K := ⟨e.equivFun w,(adjoint_ker e w).mpr hw⟩
    rw [Set.range_comp,← Submodule.map_span,b.span_eq]
    exact ⟨x,Submodule.mem_top,e.equivFun.symm_apply_apply w⟩
end Chowla.Terminal.Center
end
end

-- Chowla.Terminal.Line
/-! # A bounded integral line in the kernel of a frequency -/

noncomputable section

open OAI.Erdos3 Module Real Finset
open scoped BigOperators Classical
noncomputable section
namespace Chowla.Terminal.Center

variable {s d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem relation (u v : ℤ) {p : ℝ} (hp : 1 ≤ p)
    (hu : |(u:ℝ)| ≤ exp p) (hv : |(v:ℝ)| ≤ exp p) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a*u + b*v = 0 ∧
      |(a:ℝ)| ≤ exp p ∧ |(b:ℝ)| ≤ exp p := by
  by_cases h : u = 0
  · exact ⟨1,0,Or.inl one_ne_zero, by simp [h],by simpa using
      (Real.one_le_exp_iff.mpr (show 0 ≤ p by linarith)), by simp [(exp_pos p).le]⟩
  · exact ⟨v,-u,Or.inr (neg_ne_zero.mpr h),by ring,hv,by simpa using hu⟩

theorem int_height (a : ℤ) {p : ℝ} (ha : |(a:ℝ)| ≤ exp p) :
    RationalHeightLE (a:ℚ) ⌈exp p⌉₊ := by
  have ht : ((a.natAbs):ℝ) ≤ exp p := by simpa using ha
  exact ⟨by simpa using (Nat.cast_le.mp (ht.trans (Nat.le_ceil _)) :
    a.natAbs ≤ ⌈exp p⌉₊), by simpa using one_le_ceil_exp p⟩

theorem cost {p : ℝ} (hp : 1 ≤ p) :
    let H := ⌈exp p⌉₊
    ((2 * (H * (H * H)) * (H * (H * H)) : ℕ):ℝ) ≤ exp ((p+4)^4) := by
  have hn : 0 ≤ p := by linarith
  have he := ceil_exp_le_exp_add_one hn
  have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  dsimp only
  push_cast
  calc
    _ ≤ exp 1 * (exp (p+1) * (exp (p+1) * exp (p+1))) *
        (exp (p+1) * (exp (p+1) * exp (p+1))) := by gcongr
    _ ≤ _ := by
      simp only [← exp_add,exp_le_exp]
      nlinarith [show 0 ≤ p^4 + 16*p^3 + 96*p^2 + 250*p + 249 by positivity]

theorem line (e : Basis (Fin d) ℚ L) {p : ℝ} (hp : 1 ≤ p) {r : ℕ} (hr : 2 ≤ r)
    (v : Fin r → L) (hc : ∀ i (w : L), ⁅v i,w⁆ = 0)
    (hv : ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p)
    (hl : LinearIndependent ℚ v) (k : Fin r → ℤ) (hk : ∀ i, |(k i : ℝ)| ≤ exp p)
    (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) (hm' : ∀ i, (m i : ℝ) ≤ exp p) :
    ∃ z : L, z ≠ 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      (∀ j, rationalLogHeight (e.repr z j) ≤ (p+4)^4) ∧
      ∃ c : Fin r → ℤ, z = ∑ i, (c i:ℚ) • ((m i:ℚ) • v i) ∧
        (∑ i, c i*k i) = 0 := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨a,b,hne,hab,ha,hb⟩ := relation _ _ hp (hk i) (hk j)
  let c (t : Fin r) : ℤ := (if i = t then a else 0) + (if j = t then b else 0)
  let z : L := ∑ t, (c t:ℚ) • ((m t:ℚ) • v t)
  have eq : z = (a:ℚ) • ((m i:ℚ) • v i) + (b:ℚ) • ((m j:ℚ) • v j) := by
    simp [z,c,add_smul,Finset.sum_add_distrib,ite_smul]
  refine ⟨z,?_,?_,?_,c,rfl,?_⟩

  · intro hz
    have h : ∑ t, (c t * (m t:ℚ)) • v t = 0 := by
      simp only [z,← mul_smul] at hz
      exact hz
    have h₀ (t : Fin r) : c t = 0 := by
      have h₁ := Fintype.linearIndependent_iff.mp hl _ h t
      have ht : (m t:ℚ) ≠ 0 := by exact_mod_cast (hm t).ne'
      exact_mod_cast (mul_eq_zero.mp h₁).resolve_right ht
    exact hne.elim (fun hn => hn (by simpa [c,hij.symm] using h₀ i))
      (fun hn => hn (by simpa [c,hij] using h₀ j))
  · intro y
    rw [eq]
    simp only [add_lie,smul_lie,hc,smul_zero,add_zero]
  · intro t
    have hM (i : Fin r) : RationalHeightLE (m i:ℚ) ⌈exp p⌉₊ := by
      simpa using int_height (m i) (p:=p) (by simpa using hm' i)
    rw [eq,map_add,map_smul,map_smul,map_smul,map_smul]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact rationalLogHeight_le_of_height
      (((int_height a ha).mul ((hM i).mul (rationalHeightLE_ceil_exp (hv i t)))).add
        ((int_height b hb).mul ((hM j).mul (rationalHeightLE_ceil_exp (hv j t)))))
      (cost hp)
  · simpa [c,add_mul,Finset.sum_add_distrib,ite_mul] using hab

end Chowla.Terminal.Center
end
end

-- Chowla.Tuning.Variation
noncomputable section
open Finset Filter
namespace Chowla.Tuning
open PrimeTwist.Spectrum

lemma shift_majorant (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    {M L a : ℕ} (h : M+a ≤ L) :
    ∑ n ∈ Ioc 0 M, g (n+a) ≤ ∑ n ∈ Ioc 0 L, g n := by
  rw [← sum_image (f := g)
    (show Set.InjOn (fun n => n+a) (↑(Ioc 0 M)) from fun _ _ _ _ e => Nat.add_right_cancel e)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  simp only [mem_Ioc] at hj ⊢
  omega

lemma norm_telescope (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma base_step (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖base t (n+1) - base t n‖ ≤
      |t| * (Real.log (n+1 : ℕ) - Real.log n) := by
  let x := Real.log (n+1 : ℕ) - Real.log n
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.le_succ n)))
  have e : base t (n+1) - base t n = (osc t x - 1)*base t n := by
    rw [sub_mul,one_mul,base,base,← osc_add]
    simp [x]
  rw [e,norm_mul,norm_base,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx,mul_comm]

lemma base_variation (t : ℝ) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, ‖base t (n+1)-base t n‖ ≤ |t| * Real.log (M+1:ℕ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le M)]
    exact (add_le_add ih (base_step t (Nat.succ_pos M))).trans_eq (by rw [← mul_add,add_sub_cancel])

def variation (w : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 M, ‖w (n+1) - w n‖

theorem tuned_variation {P : Finset ℕ} {z : ℕ → ℂ} {δ t : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (hd : 0 ≤ δ) (he : ∀ p ∈ P, ‖base t p - z p‖ ≤ δ) (M : ℕ) :
    variation (tuned P z t) M ≤ 2 * (P.card * (((M:ℝ)+1)*δ)) +
        |t| * Real.log (M+1:ℕ) := by
  let f := tuned P z t
  let g := fun n => ‖f n - base t n‖
  have hT := tuned_total hp hz hd he (M+1)
  rw [Nat.cast_add,Nat.cast_one] at hT
  have h₁ : (∑ n ∈ Ioc 0 M, g (n+1)) ≤ P.card * (((M:ℝ)+1)*δ) :=
    (shift_majorant g (fun _ => norm_nonneg _) le_rfl).trans hT
  have h₂ : (∑ n ∈ Ioc 0 M, g n) ≤ P.card * (((M:ℝ)+1)*δ) :=
    (shift_majorant g (fun _ => norm_nonneg _) (a := 0) (Nat.le_succ M)).trans hT
  have h (n) : ‖f (n+1) - f n‖ ≤ g (n+1) + (‖base t (n+1)-base t n‖ + g n) := by
    refine (norm_telescope _ (base t (n+1)) _).trans (add_le_add le_rfl ?_)
    exact (norm_telescope _ (base t n) _).trans_eq (by rw [norm_sub_rev (base t n) (f n)])
  refine (sum_le_sum (s := Ioc 0 M) fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [h₁,h₂,base_variation t M]

lemma variation_shift (w : ℕ → ℂ) {M L a : ℕ} (h : M+a ≤ L) :
    ∑ n ∈ Ioc 0 M, ‖w (n+a) - w n‖ ≤ a * variation w L := by
  induction a with
  | zero => simp
  | succ a ih =>
    refine (sum_le_sum (s := Ioc 0 M) fun n _ =>
      norm_telescope (w (n+(a+1))) (w (n+a)) (w n)).trans ?_
    rw [sum_add_distrib,Nat.cast_succ,add_mul,one_mul,add_comm ((a:ℝ)*_)]
    refine add_le_add ?_ (ih (by omega))
    simp only [← Nat.add_assoc]
    exact shift_majorant (fun m => ‖w (m+1)-w m‖) (fun _ => norm_nonneg _)
      (a := a) (by omega)

end Chowla.Tuning
end

-- Chowla.Tuning.Slow
noncomputable section
open Finset Filter
namespace Chowla.Tuning

private lemma log_eventually {A B ε : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, A * Real.log (B*X) ≤ ε * X := by
  have ht : Tendsto (fun X : ℝ => B*X) atTop atTop := tendsto_id.const_mul_atTop hb
  have hp : 0 < ε / ((A+1)*B) := by positivity
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (Real.isLittleO_log_id_atTop.def hp)] with X hx h
  change ‖Real.log (B*X)‖ ≤ _ * ‖B*X‖ at h
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ B*X)] at h
  have h' := (le_abs_self _).trans h
  refine (mul_le_mul_of_nonneg_left h' ha).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq ?_
  field_simp

def Ready (z : ℕ → ℂ) (X : ℝ) (m : ℕ) (w : ℕ → ℂ) : Prop :=
  (∀ n, ‖w n‖ = 1) ∧
  (∀ p, Nat.Prime p → p ≤ m → ∀ n, 0 < n → w (p*n) = z p * w n) ∧
  (0 < m → ∀ M : ℕ, (M:ℝ) ≤ m*X → variation w M ≤ X / (m+1))

lemma ready_zero (z : ℕ → ℂ) (X : ℝ) : Ready z X 0 (fun _ => 1) :=
  ⟨by simp, fun p hp h => by have := hp.pos; omega, by simp⟩

lemma ready_eventually (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ z : ℕ → ℂ, (∀ p, p.Prime → ‖z p‖ = 1) →
      ∃ w, Ready z X m w := by
  let d := (m:ℝ)+1
  have hd : 1 ≤ d := by dsimp [d]; simp
  have hd' : 0 < d := zero_lt_one.trans_le hd
  let P := (range (m+1)).filter Nat.Prime
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hc : (P.card:ℝ) ≤ d := by
    have h : P.card ≤ m+1 := (card_filter_le ..).trans_eq (card_range _)
    unfold d
    exact_mod_cast h
  let δ := 1/(4*d^3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by
    rw [show δ = _ from rfl,div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hd (n := 3)]
  obtain ⟨T,hT,ht⟩ := uniform hp hδ hδ'
  filter_upwards [eventually_ge_atTop 1, log_eventually hT hd'
    (show 0 < 1/(2*d) by positivity)] with X hX hl z hz
  have hx : 0 < X := by linarith
  have hu : ∀ p ∈ P, ‖z p‖ = 1 := fun p h => hz p (hp p h)
  obtain ⟨t,ht',hw⟩ := ht z hu
  refine ⟨tuned P z t, tuned_unit hu t, fun p hpr h n hn =>
    tuned_prime hpr (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr⟩) hn z t, ?_⟩
  intro _ M hM
  have hb : ((M:ℝ)+1) ≤ d*X := by unfold d; linarith
  refine (tuned_variation hp hu hδ.le (fun p h => (hw p h).le) M).trans ?_
  have h₁ : 2 * (P.card * (((M:ℝ)+1)*δ)) ≤ 1/(2*d) * X := by
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul hc (mul_le_mul_of_nonneg_right hb hδ.le) (by positivity) hd'.le)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    unfold δ
    field_simp
    norm_num
  have h₂ : |t| * Real.log (M+1:ℕ) ≤ 1/(2*d) * X := by
    have htM : (1:ℝ) ≤ (M+1:ℕ) := by push_cast; simp
    exact (mul_le_mul ht' (Real.log_le_log (by positivity) (by push_cast; exact hb))
      (Real.log_nonneg htM) hT).trans hl
  exact (add_le_add h₁ h₂).trans_eq (show _ = X/d by field_simp; ring)

def Slow (X : ℕ → ℝ) (w : ℕ → ℕ → ℂ) : Prop :=
  ∀ a : ℕ, ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ M : ℕ, (M:ℝ) ≤ B*X i →
      ∑ n ∈ Ioc 0 M, ‖w i (n+a) - w i n‖ ≤ ε * X i

theorem slow_solution {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (z : ℕ → ℕ → ℂ)
    (hz : ∀ i p, Nat.Prime p → ‖z i p‖ = 1) :
    ∃ w : ℕ → ℕ → ℂ, (∀ i n, ‖w i n‖ = 1) ∧
      (∀ p, Nat.Prime p → ∀ᶠ i in atTop, ∀ n, 0 < n → w i (p*n) = z i p * w i n) ∧
      Slow X w := by
  classical
  let R := fun i m => ∃ w, Ready (z i) (X i) m w
  let m := fun i => Nat.findGreatest (R i) i
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k,hX.eventually (ready_eventually k)] with i hi he
    exact Nat.le_findGreatest hi (he (z i) (hz i))
  have hr (i) : R i (m i) := Nat.findGreatest_spec (Nat.zero_le i) ⟨_,ready_zero ..⟩
  choose w hw using hr
  refine ⟨w,fun i => (hw i).1,?_,?_⟩
  · intro p hp
    filter_upwards [hm.eventually_ge_atTop p] with i hi
    exact (hw i).2.1 p hp hi
  intro a B hB ε hε
  have hm' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  filter_upwards [hm.eventually_gt_atTop 0,hm'.eventually_ge_atTop (B+a),
    hm'.eventually_ge_atTop (a/ε),hX.eventually_ge_atTop 1] with i hi hl hc h M hM
  change B+a ≤ (m i:ℝ) at hl
  change (a:ℝ)/ε ≤ (m i:ℝ) at hc
  have hx : 0 < X i := by linarith
  have hs : (↑(M+a):ℝ) ≤ (m i:ℝ)*X i := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hl hx.le]
  refine (variation_shift (w i) (M := M) (a := a) le_rfl).trans
    ((mul_le_mul_of_nonneg_left ((hw i).2.2 hi _ hs) (Nat.cast_nonneg a)).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hc) hx.le]

end Chowla.Tuning
end
