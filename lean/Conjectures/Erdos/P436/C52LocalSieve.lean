import Mathlib
import Conjectures.Erdos.P436.C49Ascent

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

-- Chowla.LocalSieve.Cover
/-! # Quantitative covers from a bounded chart

A Lipschitz surjection from a bounded coordinate box yields a single
code for all points. The code can be used on any trajectory.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped NNReal
namespace Chowla.LocalSieve

variable {X ι : Type*} {C r : ℝ}

/-- A code of prescribed cardinality and diameter. -/
def Code (d : X → X → ℝ) (C r : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ C ∧ ∃ y : X → Fin n, ∀ x x', y x = y x' → d x x' ≤ r

theorem Code.cover {d : X → X → ℝ} (c : Code d C r) (N : ℕ) (traj : ℕ → X) :
    ∃ n : ℕ, (n : ℝ) ≤ C ∧ ∃ y : ℕ → Fin n, Cover N d traj y r := by
  obtain ⟨n,hn,y,hy⟩ := c
  exact ⟨n,hn,y ∘ traj,fun _ _ _ _ he => hy _ _ he⟩

theorem code_of_centers [PseudoMetricSpace X] [Fintype ι] (centers : ι → X)
    (h : ∀ x, ∃ i, dist x (centers i) ≤ r) (hc : (Fintype.card ι : ℝ) ≤ C) :
    Code (dist : X → X → ℝ) C (2*r) := by
  choose idx hi using h
  refine ⟨Fintype.card ι,hc,Fintype.equivFin ι ∘ idx,?_⟩
  intro x y he
  have hij : idx x = idx y := (Fintype.equivFin ι).injective he
  have hx := hi x
  rw [hij] at hx
  rw [two_mul]
  exact (dist_triangle_right x y (centers (idx y))).trans (add_le_add hx (hi y))

theorem code_of_box [PseudoMetricSpace X] [Fintype ι]
    (f : (ι → ℝ) → X) {K : ℝ≥0} {B u : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B})
    (hc : ∀ x, ∃ v, (∀ i, |v i| ≤ B) ∧ f v = x) {D : ℕ} (hD : 2 ≤ D)
    (hu : 0 ≤ u) (hι : (Fintype.card ι : ℝ) ≤ u)
    (hb : B ≤ Real.exp ((u + D)^D)) (hk : (K : ℝ) ≤ Real.exp ((u + D)^D))
    (hi : 1/r ≤ Real.exp ((u + D)^D)) :
    Code (dist : X → X → ℝ) (Real.exp ((u + (D+5 : ℕ))^(D+5))) (2*r) := by
  classical
  obtain ⟨centers, h⟩ := exists_finite_metric_cover_of_box f hB hr hf hc
  apply code_of_centers centers h
  rw [Fintype.card_fun, Fintype.card_fin]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    boxCoverCount_le_exp D _ hD K hB.le hr hu hι hb hk hi

theorem uniform_of_code {P H H₀ Q : ℕ} {T : ℝ} {d : X → X → ℝ}
    (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hs : Room P H₀ Q C T)
    (c : Code d C (2*(1/(8*(Q : ℝ)*T)))) (traj : ℕ → X) :
    Uniform P (P*H) Q T d traj := by
  rw [show 2*(1/(8*(Q : ℝ)*T)) = 1/(4*(Q : ℝ)*T) by ring] at c
  obtain ⟨n,hn,y,hy⟩ := c.cover (P*H) traj
  rw [← Fintype.card_fin n] at hn
  exact uniform_of_cover hP h₀ hp hh hQ hT hn hs hy

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Terminal
/-! # The zero-dimensional leaf in the lift induction -/

noncomputable section

noncomputable section
open Chowla.Law Chowla.LocalLift
namespace Chowla.LocalSieve

variable {G J X : Type*} [Group G] [Group J]
  {D : Orbit G J X} {g : G} {A : Transport.Action G}
  {P N Q H H₀ : ℕ} {T C : ℝ}

/-- A preassigned lift of g read on every prime progression is the only
possible local lift when the trajectory projection is injective. -/
theorem Uniform.terminal (h : J) (hh : D.π h = g) (inj : Function.Injective D.π)
    (B : Transport.Action J)
    (nat : ∀ (p : primes P) (b : Fin p.val), D.π (B p b h) = A p b g)
    (res : ∀ (p : primes P) (b : Fin p.val) (i : ℕ),
      D.read (B p b h) i = D.read h (b.val+p.val*i))
    (u : Uniform P N Q T D.d (D.read h)) :
    (D.problem A g N Q).Holds (primes P) N (1/T) (1/T) := by
  rw [one_div]
  exact Orbit.terminal h hh inj B nat res u

theorem terminal_of_code (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hH : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hs : Room P H₀ Q C T)
    (c : Code D.d C (2*(1/(8*(Q : ℝ)*T))))
    (h : J) (hh : D.π h = g) (inj : Function.Injective D.π) (B : Transport.Action J)
    (nat : ∀ (p : primes P) (b : Fin p.val), D.π (B p b h) = A p b g)
    (res : ∀ (p : primes P) (b : Fin p.val) (i : ℕ),
      D.read (B p b h) i = D.read h (b.val+p.val*i)) :
    (D.problem A g (P*H) Q).Holds (primes P) (P*H) (1/T) (1/T) :=
  (uniform_of_code hP h₀ hp hH hQ hT hs c (D.read h)).terminal h hh inj B nat res

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.BCH
/-! # A uniform trajectory theorem on rational BCH nilmanifolds

The bounded representatives theorem supplies the coordinate box.
The quotient projection is Lipschitz there with the quantitative
constant from the BCH metric estimates. These two inputs furnish a
finite code with the required size bound.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace Chowla.LocalSieve

/-- Uniformity in the dimension and the coefficient, lattice and
inverse-radius bounds. The exponent depends only on the step and the
fixed exponent in the inverse-radius bound. -/
theorem bch_code (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (u r : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (H : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      0 < r → 1/r ≤ Real.exp ((u+2)^a) →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      Code (dist : X → X → ℝ) (Real.exp ((u+D)^D)) (2*r) := by
  obtain ⟨C₀,hC₀,hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C,hC,hbudget⟩ := exists_bch_partition_input_exp_bound s a C₀ hC₀
  refine ⟨C+5,by omega,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H u r hl hin hout hc hu hd hH hl' hr hri
  let := realificationQuotientMetricSpace e Γ l hl hout
  let B : ℝ≥0 := ⟨Real.exp ((u + C₀)^C₀), Real.exp_nonneg _⟩
  let K := bchBoxMetricConstant s (Fintype.card ι) H B
  let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
  let Λ := Γ.map NilpotentLieBCHGroup.realificationHom
  let φ := basisHomeomorph (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  let f : (ι → ℝ) → G ⧸ Λ := fun v => QuotientGroup.mk (φ.symm v)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B} :=
    lipschitzOn_quotient_basisHomeomorph_symm_box (e.baseChange ℝ) (lieStructureConstants e)
      (fun i j k => (realLieBasis_structure e i j k).symm) hc Λ
      (realification_subgroup_closed_discrete e Γ l hl hout).1 B hB
  have hcov : ∀ x, ∃ v : ι → ℝ, (∀ i, |v i| ≤ B) ∧ f v = x := by
    intro x
    induction x using Quotient.inductionOn with
    | h g =>
      obtain ⟨z,hz,γ,hγ,hg⟩ := hrep e hnil Γ l H u hl hin hc hu hd hH hl' g
      refine ⟨φ z,hz,?_⟩
      unfold f
      rw [Homeomorph.symm_apply_apply, hg]
      exact (quotient_mk_mul_mem Λ z ⟨γ,hγ⟩).symm
  obtain ⟨hb,hk,hri'⟩ := hbudget (Fintype.card ι) H u hu hd hH
  exact code_of_box f (Real.exp_pos _) hr hf hcov hC hu hd hb hk (hri.trans hri')

/-- The large sieve comparison for every trajectory on a realified
nilmanifold. The same numerical threshold works for all manifolds with
the indicated bounds. -/
theorem bch_uniform (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), 200^4 ≤ P → 2 ≤ H₀ → H₀ ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → 8*(Q : ℝ)*T ≤ Real.exp ((u+2)^a) →
      Room P H₀ Q (Real.exp ((u+D)^D)) T →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P*H) Q T dist traj := by
  obtain ⟨D,hD,h⟩ := bch_code s a
  refine ⟨D,hD,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hP h₀ hp hh hQ hT hi hs
  let := realificationQuotientMetricSpace e Γ l hl hout
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have c := h e hnil Γ l Ht u (1/(8*(Q : ℝ)*T)) hl hin hout hc hu hd hHt hl'
    (by positivity) (by simpa only [one_div,inv_inv] using hi)
  exact uniform_of_code hP h₀ hp hh hQ hT hs c

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Bounds
/-! # A single enlargement for the large sieve budget

When Q and the inverse tolerance are bounded by exp u, the log of the
required base length is bounded by a fixed polynomial in u. The prime
band only enters through its logarithm.
-/

noncomputable section

noncomputable section
open Real
namespace Chowla.LocalSieve

variable {u T : ℝ} {D H₀ Q P : ℕ}

theorem radius_bound (hu : 0 ≤ u) (hq : (Q:ℝ) ≤ exp u) (ht : T ≤ exp u)
    (ht' : 0 ≤ T) : 8*(Q:ℝ)*T ≤ exp ((u+2)^3) := by
  calc
    _ ≤ exp 8 * exp u * exp u :=
      mul_le_mul (mul_le_mul (by linarith only [add_one_le_exp 8]) hq
        (Nat.cast_nonneg _) (exp_pos _).le) ht ht' (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [hu,sq_nonneg u,pow_nonneg hu 3]

private theorem enlarge (hu : 0 ≤ u) (hD : 2 ≤ D) :
    2 * (524288 + 7*u + (u+D)^D) ≤ (u + (D+10 : ℕ))^(D+10) := by
  let w := u + (D+10 : ℕ)
  have hw : 10 ≤ w := by unfold w; push_cast; linarith only [hu,Nat.cast_nonneg D (α := ℝ)]
  have hw' : 1 ≤ w := by linarith only [hw]
  have h₁ : 1 ≤ w^D := one_le_pow₀ hw'
  have h₂ : u ≤ w^D :=
    (le_add_of_nonneg_right (Nat.cast_nonneg (D+10))).trans
      (le_self_pow₀ hw' (by omega))
  have h₃ : (u+D)^D ≤ w^D :=
    pow_le_pow_left₀ (by positivity)
      (by unfold w; push_cast; linarith) _
  have h₄ : 2000000 ≤ w^10 :=
    (by norm_num : (2000000:ℝ) ≤ 10^10).trans (pow_le_pow_left₀ (by norm_num) hw _)
  change _ ≤ w^(D+10)
  rw [pow_add]
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₁)]

theorem room_of_power (hu : 0 ≤ u) (hD : 2 ≤ D)
    (h₀ : 1 ≤ H₀) (hq : (Q:ℝ) ≤ exp u) (ht : T ≤ exp u) (ht' : 0 ≤ T)
    (hl : log P ≤ (H₀:ℝ)^(1/5:ℝ))
    (hsize : exp ((u + (D+10 : ℕ))^(D+10)) ≤ H₀) :
    Room P H₀ Q (exp ((u+D)^D)) T := by
  let A := 524288*(Q:ℝ)^3 * exp ((u+D)^D) * T^4
  have hA : A ≤ exp (524288 + 7*u + (u+D)^D) := by
    have hnum : 524288 ≤ exp (524288 : ℝ) := by linarith only [add_one_le_exp 524288]
    calc
      _ ≤ exp 524288 * (exp u)^3 * exp ((u+D)^D) * (exp u)^4 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hnum (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (by positivity)
              (exp_pos _).le) (exp_pos _).le)
          (pow_le_pow_left₀ ht' ht _) (by positivity) (by positivity)
      _ = _ := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
  have hsq : A^2 ≤ (H₀:ℝ) := by
    apply (pow_le_pow_left₀ (by unfold A; positivity) hA 2).trans
    rw [← exp_nat_mul, Nat.cast_ofNat]
    exact (exp_le_exp.mpr (enlarge hu hD)).trans hsize
  have hlog : log P ≤ √(H₀:ℝ) := by
    rw [sqrt_eq_rpow]
    exact hl.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast h₀) (by norm_num))
  have hA' : 0 ≤ A := by unfold A; positivity
  have hroot : A ≤ √(H₀:ℝ) := (le_sqrt hA' (Nat.cast_nonneg _)).mpr hsq
  exact ((mul_le_mul_of_nonneg_left hlog hA').trans
    (mul_le_mul_of_nonneg_right hroot (sqrt_nonneg _))).trans_eq
      (mul_self_sqrt (Nat.cast_nonneg _))

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Manifold
/-! # The zero-kernel estimate in the geometric parameter range -/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace Chowla.LocalSieve

theorem bch_uniform_power (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → (Q : ℝ) ≤ Real.exp u → T ≤ Real.exp u →
      Real.log P ≤ (H₀:ℝ)^(1/5:ℝ) → Real.exp ((u+D)^D) ≤ H₀ →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P*H) Q T dist traj := by
  obtain ⟨D,hD,h⟩ := bch_uniform s 3
  refine ⟨D+10,by omega,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hp hh hQ hT hq ht hlog hsize
  have hd' : 12 ≤ D+10 := by omega
  have hlower : (12 : ℝ) ≤ u + (D+10 : ℕ) :=
    (by exact_mod_cast hd' : (12:ℝ) ≤ (D+10 : ℕ)).trans (le_add_of_nonneg_left hu)
  have hbase : (200:ℝ)^4 ≤ H₀ := by
    calc
      _ ≤ 12^12 := by norm_num
      _ ≤ (u + (D+10 : ℕ))^12 := pow_le_pow_left₀ (by norm_num) hlower _
      _ ≤ (u + (D+10 : ℕ))^(D+10) :=
        pow_le_pow_right₀ (by linarith only [hlower]) hd'
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hsize)
  have hbase' : 200^4 ≤ H₀ := by exact_mod_cast hbase
  have hp' := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans hp
  have hT' := zero_le_one.trans hT
  exact h e hnil Γ l Ht u hl hin hout hc hu hd hHt hl' P H₀ H Q T
    (hbase'.trans hp') (by omega) hp' hh hQ hT (radius_bound hu hq ht hT')
    (room_of_power hu hD (by omega) hq ht hT' hlog hsize)

end Chowla.LocalSieve
end
end

-- Chowla.LocalLift.Leaf
/-! # The intrinsic zero-kernel comparison -/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem Data.injective (h : Data D B π k p) (hi : Function.Injective π) :
    Function.Injective h.orbit.π := by
  have hreal : Function.Injective (realificationLieHom π) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) π.toLinearMap hi
  intro u v he
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change u.log = v.log
  apply coefficients.injective
  apply Finsupp.ext
  intro a
  apply hreal
  have hh := congrArg (fun g : Transport.Orbit B.filtration.realification =>
    coefficients g.log a) he
  change coefficients (Direct.projectOrbit D.filtration B.filtration π h.layers u).log a =
    coefficients (Direct.projectOrbit D.filtration B.filtration π h.layers v).log a at hh
  rw [Direct.projectOrbit_log,Direct.projectOrbit_log,coefficients_map,coefficients_map] at hh
  exact hh

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem Data.inj_of_zero (h : Data D B π 0 p) : Function.Injective π := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h.kernel))

theorem Comparison.zero (s : ℕ) : ∃ C, 2 ≤ C ∧ Comparison s 0 C := by
  obtain ⟨C,hC,hs⟩ := LocalSieve.bch_uniform_power s
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D B π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hlog _ hsize g hg
  obtain ⟨u,hu⟩ := hg
  have hp₀ : 0 ≤ p := by linarith
  have hsc (i j k) :
      RationalHeightLE (lieStructureConstants D.basis i j k) ⌊Real.exp p⌋₊ := by
    obtain ⟨ha,hb⟩ := (rationalLogHeight_le_iff ..).mp (A.source.2.2.1 i j k)
    exact ⟨Nat.le_floor ha,Nat.le_floor hb⟩
  let := D.metricSpace
  have uni := hs D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice
    D.grid _ p D.grid_pos D.inner_grid D.outer_grid hsc hp₀
    (by simpa only [Fintype.card_fin] using A.source.1) (Nat.floor_le (Real.exp_pos p).le)
    A.source.2.1 P H₀ H Q T hP hH hQ hT hq ht hlog hsize (A.orbit.read u)
  refine LocalSieve.Uniform.terminal u hu (A.injective A.inj_of_zero)
    (Transport.progression D.filtration.realification) ?_ ?_ uni
  · intro q b
    rw [← hu]
    exact Direct.projectOrbit_progression _ _ _ A.layers _ _ _
  · exact fun q b n => A.progression_read q b u n

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Power
/-! # Quantitative closure of the kernel induction

The number of choices and the bound for a child's geometry come from
the current node. The inverse precision of the child is then chosen
uniformly at the common enlarged bound. A finite composition of the
resulting bounds is absorbed in a single exponent depending only on
the initial degree and kernel dimension.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.LocalLift

/-- Class of the next problems. The source model and its dimension
can change, as can the geometric data on the projected problem. -/
inductive Ranked (s k P H : ℕ) (p : ℝ) : Problem.{0} → Prop where
  | intrinsic {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      (A : Data D B π k p) {Q : ℕ} (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ Real.exp p)
      {g} (hg : g ∈ A.orbit.π.range) :
      Ranked s k P H p (A.orbit.problem (Transport.progression B.filtration.realification)
        g (P*H) Q)

structure Scales (P H₀ H : ℕ) (p : ℝ) : Prop where
  ge : 2 ≤ p
  prime : H₀^2 ≤ P
  length : H₀ ≤ H
  upper : Real.log P ≤ (H₀:ℝ)^(1/5:ℝ)
  lower : (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P

/-- The budget of the current node uses `2*T` and the chosen list
size. No data from deeper levels are required. -/
def Reduces (s k C : ℕ) : Prop :=
  ∀ (P H₀ H : ℕ) (p T : ℝ), Scales P H₀ H p → 1 ≤ T → T ≤ Real.exp p →
    Real.exp ((p+C)^C) ≤ H₀ →
    ∀ D, Ranked s (k+1) P H p D →
      D.Holds (Law.primes P) (P*H) (1/T) (1/T) ∨
      ∃ m : ℕ, 2*T*(m+1) ≤ Real.exp ((p+C)^C) ∧
        D.Step (Law.primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H ((p+C)^C))

variable {s k C C' P H₀ H : ℕ} {p T : ℝ} {D : Problem.{0}}

lemma Ranked.mono (h : Ranked s k P H p D) {q : ℝ} (hp : p ≤ q) :
    Ranked s k P H q D := by
  cases h with
  | intrinsic a hQ hq hg =>
    exact .intrinsic (a.mono le_rfl hp) hQ (hq.trans (Real.exp_le_exp.mpr hp)) hg

lemma Ranked.holds (h : Ranked s k P H p D) (hc : Comparison s k C)
    (sc : Scales P H₀ H p) (hT : 1 ≤ T) (ht : T ≤ Real.exp p)
    (hroom : Real.exp ((p+C)^C) ≤ H₀) :
    D.Holds (Law.primes P) (P*H) (1/T) (1/T) := by
  cases h with
  | intrinsic a hQ hq hg =>
    exact hc _ _ _ p sc.ge a P H₀ H _ T sc.prime sc.length hQ hT hq ht
      sc.upper sc.lower hroom _ hg

lemma step_account {m : ℕ} {q : ℝ} (ht : 0 < T)
    (hstep : D.Step (Law.primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q))
    (hb : 2*T*(m+1) ≤ Real.exp q)
    (ih : ∀ E, Ranked s k P H q E →
      E.Holds (Law.primes P) (P*H) (1/Real.exp q) (1/Real.exp q)) :
    D.Holds (Law.primes P) (P*H) (1/T) (1/T) := by
  have he : (m+1:ℝ) * (1 / Real.exp q) ≤ 1 / (2*T) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul,mul_comm]
    exact hb
  have ha : 1/(2*T)+1/(2*T) = 1/T := by field_simp; ring
  refine (hstep.holds ih (by positivity)).mono ?_ ?_
  · rw [← ha]
    refine add_le_add (le_trans ?_ he) le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg m) : (1:ℝ) ≤ m+1) (by positivity : 0 ≤ 1/Real.exp q)
  · rw [← ha]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1 / Real.exp q)).trans he)

theorem Reduces.close (h : Reduces s k C) (hC : 2 ≤ C) (ih : Comparison s k C') :
    ∃ a, 2 ≤ a ∧ Comparison s (k+1) a := by
  let B := (Polynomial.X + Polynomial.C C : Polynomial ℕ)^C
  obtain ⟨a,ha,hbudget⟩ := exists_natPolynomial_eval_budget
    (B + (B + Polynomial.C C')^C')
  refine ⟨a,ha,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D' B' π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hi lo hroom g hg
  let q := (p+C)^C
  have hp' : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : 2 ≤ q :=
    (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
      (le_self_pow₀ (by linarith : 1 ≤ p+C) (by omega : C ≠ 0))
  have hb : q + (q+C')^C' ≤ (p+a)^a := by
    simpa [B,q,Polynomial.eval₂_pow] using hbudget p (by linarith)
  have hnow : Real.exp q ≤ H₀ :=
    (Real.exp_le_exp.mpr ((le_add_of_nonneg_right (by positivity)).trans hb)).trans hroom
  have hnext : Real.exp ((q+C')^C') ≤ H₀ :=
    (Real.exp_le_exp.mpr ((le_add_of_nonneg_left hq₀).trans hb)).trans hroom
  rcases h P H₀ H p T ⟨hp,hP,hH,hi,lo⟩ hT ht hnow _ (.intrinsic A hQ hq hg) with done|step
  · exact done
  obtain ⟨m,hcount,hstep⟩ := step
  exact step_account (zero_lt_one.trans_le hT) hstep hcount
    (fun _ hE => hE.holds ih ⟨hq₂,hP,hH,hi,lo⟩
      (Real.one_le_exp_iff.mpr hq₀) le_rfl hnext)

theorem kernel_induction (s : ℕ) (step : ∀ k, ∃ C, 2 ≤ C ∧ Reduces s k C) (k : ℕ) :
    ∃ C, 2 ≤ C ∧ Comparison s k C := by
  induction k with
  | zero => exact Comparison.zero s
  | succ k ih =>
    obtain ⟨a,ha,hstep⟩ := step k
    obtain ⟨b,_,hb⟩ := ih
    exact hstep.close ha hb

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Mean
/-! # The central-average child

An invariant observable may be read on the rational quotient. A lift of
a global polynomial into the original manifold is adjusted by one
constant central translation. Thus the global comparison needs no
approximation in this branch.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.CircleFourier OAI.Erdos3.VectorPolynomial
open OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)
open Vertical (family quotientExponent quotientExponent_two)
open Vertical.Central (action action_coe direction direction_eq)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e n k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M} {v : L}

theorem Data.constant_translate (a : Data D B π k p) (hz : ∀ w : L, ⁅v,w⁆ = 0)
    (hv : π v = 0) (t : Vertical.Angle) :
    let := D.metricSpace
    ∃ z, a.orbit.π z = 1 ∧ ∀ u i, a.orbit.read (z*u) i =
      (action D v hz).act t (a.orbit.read u i) := by
  let := D.metricSpace
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective t
  let x : D.RealGroup := realBCHLine (direction D v) r
  let z := D.filtration.realification.constantPolynomialOrbit (fun _ : Unit => 1) x
  refine ⟨z,?_,?_⟩
  · apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    change VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ)
      (monomial (0 : Unit →₀ ℕ) x.coord) = 0
    have hx : realificationLieHom π x.coord = 0 := by
      change realificationLieHom π (r • direction D v) = 0
      rw [direction_eq,map_smul,map_smul,realificationLieHom_inclusion,hv,map_zero,
        smul_zero,smul_zero]
    rw [map_monomial]
    change monomial (0 : Unit →₀ ℕ) (realificationLieHom π x.coord) = _
    rw [hx,monomial,TensorProduct.tmul_zero]
  · intro u i
    rw [action_coe]
    simp only [orbit,OrbitNet.point,z,map_mul,NilpotentLieFiltration.polynomialOrbitEval_constant]
    rfl

variable {N P Q Q' H T : ℕ} {ε : ℝ}
  {g : Transport.Orbit B.filtration.realification}

theorem Data.mean_transfer (a : Data D B π (k+1) p)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) (hv : π v = 0) (I : LieIdeal ℚ L)
    (hI : I.toSubmodule = Submodule.span ℚ {v}) (hI' : ∀ x ∈ I, π x = 0)
    [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (E : RationalFilteredNilmanifold (L ⧸ I) s n)
    (hf : E.filtration = quotientFiltration D.filtration I)
    (hΓ : E.lattice ≤ D.lattice.map (mapOfSteps
      (hL:=D.filtration.lowerCentralSeries_eq_bot) (hM:=E.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap I)))
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ p)
    (hE : E.GeometryComplexityLE p)
    {q : ℝ} (a' : Data E B (lieQuotientDescend I π hI') k q)
    (hp : 0 ≤ p) (hQ : (Q:ℝ) ≤ Real.exp p)
    (hQ' : Real.exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (hqq : Q ≤ Q')
    {C : Problem.{0} → Prop}
    (hc : C (a'.orbit.problem (Transport.progression B.filtration.realification) g N Q')) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    (a.orbit.problem l g N Q).Branch P N ε T 0 1 C
      (a.orbit.averaged l g N Q (action D v hz) ε) := by
  let := D.metricSpace
  let := E.metricSpace
  let l := Transport.progression B.filtration.realification
  let f := projectOrbit D.filtration E.filtration (lieQuotientMap I) (quotient_layers I hf)
  have hproj (u) : a'.orbit.π (f u) = a.orbit.π u :=
    DFunLike.congr_fun (projection_comp D.filtration E.filtration B.filtration
      (lieQuotientMap I) (lieQuotientDescend I π hI') (quotient_layers I hf) a'.layers
      a.layers (fun _ => rfl)) _
  refine Problem.Branch.singleton _ hc ?_
  rintro r _ b F hF - ⟨h,hh,rfl⟩ hgap
  change ℕ → D.Space → ℂ at F
  have htest : LocalSieve.Allowed (X := D.Space) N Q dist F := hF
  obtain ⟨G,hG,hg⟩ := Vertical.descend_allowed D v hz I hI E hp a.source hE hΓ
    (fun i j => he j i) hQ hQ' hqq F htest
  have hag (n : ℕ) (hn : n < N) (u) (i : ℕ) :
      G n (a'.orbit.read (f u) i) = family (action D v hz) F n (a.orbit.read u i) := by
    simp only [orbit,OrbitNet.point,f,Direct.projectOrbit_eval]
    exact hg _ hn _
  refine ⟨G,hG,a'.orbit.read (f h),⟨f h,(hproj h).trans hh,rfl⟩,?_,?_⟩
  · refine hgap.trans_eq (congrArg (· + ε) ?_)
    exact expect_congr rfl fun i hi =>
      congrArg Complex.re (hag _ (Minimax.lt_length.mp (mem_range.mp hi)) h i).symm
  · rintro z ha - ⟨u',hu',rfl⟩
    obtain ⟨u,rfl⟩ := quotient_surjective I hf u'
    have hu := (hproj u).symm.trans hu'
    obtain ⟨t,hle⟩ := Vertical.overall_translate (action D v hz) htest (a.orbit.read u)
    obtain ⟨w,hw,ha'⟩ := a.constant_translate hz hv t
    have hw' := ha (a.orbit.read (w*u))
      ⟨w*u,by rw [map_mul,hw,one_mul]; exact hu,rfl⟩
    rw [show a.orbit.read (w*u) = fun n => (action D v hz).act t (a.orbit.read u n)
        from funext (ha' u)] at hw'
    refine (le_of_eq ?_).trans (hle.trans hw')
    exact expect_congr rfl fun i hi => congrArg Complex.re (hag _ (mem_range.mp hi) u i)

def meanHeight (s : ℕ) (p : ℝ) :=
  changeHeight (quotientHeight p) + ((quotientHeight p + 1 + quotientExponent s)^
    (quotientExponent s) + 1)

set_option maxRecDepth 4096 in
theorem Data.mean_branch (a : Data D B π (k+1) p)
    (hp : 0 ≤ p) (hz : ∀ w : L, ⁅v,w⁆ = 0) (hne : v ≠ 0) (hv : π v = 0)
    (hsize : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ Real.exp p) (hg : g ∈ a.orbit.π.range)
    {q : ℝ} (hfinal : meanHeight s p ≤ q) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    (a.orbit.problem l g (P*H) Q).Branch P (P*H) ε T 0 1 (Ranked s k P H q)
      (a.orbit.averaged l g (P*H) Q (action D v hz) ε) := by
  let := D.metricSpace
  let l := Transport.progression B.filtration.realification
  let I := centralIdeal v hz
  obtain ⟨n,_,E,hf,hΓ,hE,he⟩ := quotient_model D v I rfl hp a.source hsize
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I)) := inferInstance
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ I)) := intrinsic_t2 E
  let := E.metricSpace
  have ha := quotientHeight_ge hp
  let a₀ := a.mono le_rfl ha
  have hI' := central_vanish hz hv
  have hp' := hp.trans ha
  let a' := a₀.quotient hp' I hI' (central_mem v hz) hne E hf hE he
  let r := (quotientHeight p+1+quotientExponent s)^(quotientExponent s)
  let Q' := ⌈Real.exp r⌉₊
  have hr : quotientHeight p ≤ r := by
    have h := quotientExponent_two s
    unfold r
    exact ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right
      (Nat.cast_nonneg _))).trans (le_self_pow₀ (by linarith) (by omega))
  have hqq : Q ≤ Q' := Nat.cast_le (α := ℝ) |>.mp
    (hq.trans ((Real.exp_le_exp.mpr (ha.trans hr)).trans (Nat.le_ceil _)))
  refine a₀.mean_transfer (N := P*H) (P := P) (g := g) (ε := ε) (T := T)
    (C := Ranked s k P H q) (Q := Q) (Q' := Q') hz hv I rfl hI' E hf hΓ.le he hE a' hp'
    (hq.trans (Real.exp_le_exp.mpr ha)) (Nat.le_ceil _) hqq ?_
  have hr' := hp'.trans hr
  have hc := changeHeight_ge hp'
  have hc' : changeHeight (quotientHeight p) ≤ q :=
    (le_add_of_nonneg_right (add_nonneg hr' zero_le_one)).trans hfinal
  have hq' : r+1 ≤ q := (le_add_of_nonneg_left (hp'.trans hc)).trans hfinal
  refine Ranked.intrinsic (a'.mono le_rfl hc') (hQ.trans hqq)
    ((ceil_exp_le_exp_add_one hr').trans (Real.exp_le_exp.mpr hq')) ?_
  obtain ⟨u,hu⟩ := hg
  refine ⟨projectOrbit D.filtration E.filtration (lieQuotientMap I) (quotient_layers I hf) u,?_⟩
  exact (DFunLike.congr_fun (projection_comp D.filtration E.filtration B.filtration
    (lieQuotientMap I) (lieQuotientDescend I π hI') (quotient_layers I hf) a'.layers
    a.layers (fun _ => rfl)) _).trans hu

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Split
/-! # An excess local average forces a proper subgroup

The selected test is a single vertical character on a subprogression.
The subgroup criterion applies at the ambient scale H even though
the exact length of the sampled line can differ from H.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.CircleFourier OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

namespace Chowla.LocalLift
open Law (primes mem_primes)
open Minimax (length lt_length)
open Vertical

variable {P H p Q : ℕ} {b : Fin p}

theorem line_lengths (hH : 2 ≤ H) (hp : p ∈ primes P) (b : Fin p) :
    p ≤ P*H ∧ H ≤ 4 * length (P*H) b ∧ length (P*H) b ≤ H := by
  obtain ⟨⟨h,h'⟩,_⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hpn : p ≤ P*H := h'.le.trans ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))
  have hl : 1 ≤ length (P*H) b := Minimax.length_pos hpn b
  refine ⟨hpn,?_,not_lt.mp (fun hlt =>
    (Nat.mul_le_mul_right H h).not_gt (lt_of_le_of_lt (Nat.le_add_left _ _) (lt_length.mp hlt)))⟩
  let m := length (P*H) b
  have he : P*H ≤ b.val+p*m := not_lt.mp (fun h => (lt_length.mpr h).false)
  apply Nat.le_of_mul_le_mul_left _ hP
  calc
    _ ≤ b.val+p*m := he
    _ ≤ p*(1+m) := by rw [mul_add,mul_one]; exact Nat.add_le_add_right b.isLt.le _
    _ ≤ (2*P)*(2*m) := Nat.mul_le_mul h'.le (by omega)
    _ = _ := by change 2*P*(2*m) = P*(4*m); ring

private theorem nontrivial_angle {k : ℤ} (hk : k ≠ 0) :
    ∃ r : ℝ, character (k • (r : Angle)) ≠ 1 := by
  refine ⟨1 / 2 / k,?_⟩
  rw [half_turn hk]
  norm_num

universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem avoid_line (v : L) (hz : ∀ w : L, ⁅v,w⁆ = 0)
    {K : LieSubalgebra ℚ L} {T : D.Niltest StepDrop.wt} (h : StepDrop.Avoids D T K)
    {k : ℤ} (hk : k ≠ 0)
    (hf : let := D.metricSpace; ∀ (t : Angle) y, T.observable ((Central.action D v hz).act t y) =
      character (k • t) * T.observable y) : v ∉ K := by
  let := D.metricSpace
  intro hmem
  obtain ⟨r,hr⟩ := nontrivial_angle hk
  let z : D.RealGroup := realBCHLine (Central.direction D v) r
  have hm : z.coord ∈ realificationLieSubalgebra K := by
    change r • Central.direction D v ∈ realificationLieSubalgebra K
    rw [Central.direction_eq]
    exact (realificationLieSubalgebra K).smul_mem _ ((realificationLieSubalgebra K).smul_mem _
      ((rational_inclusion_mem_realificationLieSubalgebra_iff K v).mpr hmem))
  refine hr (h z hm (realBCHLine_commute _ (Central.direction_central D v hz) r) _ ?_)
  intro x
  have hact := hf (r:Angle) x
  rw [Central.action_coe] at hact
  exact hact

/-- Logarithmic size for a vertical test and its subprogression. -/
def verticalSize (u : ℝ) := 43*(u^2+3*u)

private theorem line_exp {r : ℝ} (hr : 2 ≤ r) (hH : 2 ≤ H) (hp : p ∈ primes P)
    (b : Fin p) :
    Real.exp (-(43*r))*H ≤ Real.exp (-(41*r))*length (P*H) b := by
  obtain ⟨_,hl,_⟩ := line_lengths hH hp b
  have hf : (4:ℝ) ≤ Real.exp (2*r) := by linarith [Real.add_one_le_exp (2*r)]
  have hc : Real.exp (-(43*r))*4 ≤ Real.exp (-(41*r)) := by
    refine (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (-(43*r)) * (4 * (length (P*H) b:ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Real.exp_pos _).le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)


theorem split {C : ℕ} (crit : StepDrop.Criterion.{u} s C)
    (D : RationalFilteredNilmanifold L s d)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hz : ∀ y : L, ⁅v,y⁆ = 0)
    {u T : ℝ} (hu : 2 ≤ u) (hD : D.GeometryComplexityLE u)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ u)
    (hQ : (Q:ℝ) ≤ Real.exp u) (hT : 1 ≤ T) (ht : T ≤ Real.exp u)
    (hroom : Real.exp ((verticalSize u+C)^C) ≤ H)
    (hH : 2 ≤ H) (hp : p ∈ primes P) (b : Fin p)
    (g : Transport.Orbit D.filtration.realification)
    (F : ℕ → D.Space → ℂ) :
    let := D.metricSpace
    let h : ℕ → D.Space := fun i =>
      OrbitNet.point D.filtration.realification D.realLattice g i
    LocalSieve.Allowed (P*H) Q dist F →
    along (P*H) b (family (Central.action D v hz) F) h + 1 / (2*T)
      < along (P*H) b F h →
    ∃ K : LieSubalgebra ℚ L, StepDrop.Small D K ((verticalSize u+C)^C) ∧ v ∉ K ∧
      StepDrop.Split D (D.filtration.realification.polynomialOrbitCoordinates StepDrop.wt g)
        K H ((verticalSize u+C)^C) := by
  intro _ h hF hgap
  let r := u^2 + 3*u
  have hr : 2 ≤ r := by unfold r; nlinarith
  have hru : u+1 ≤ r := by unfold r; nlinarith
  have hur : u ≤ r := by linarith
  have hq : (Q:ℝ) ≤ Real.exp r := hQ.trans (Real.exp_le_exp.mpr hur)
  have hbig : (2:ℝ)*Real.exp u ≤ Real.exp r := by
    refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] :
      (2:ℝ) ≤ Real.exp 1) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp : Real.exp (-r) ≤ 1/(2*T) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by linarith) ((by linarith : 2*T ≤ 2*Real.exp u).trans hbig)
  obtain ⟨hpn,_,hlen⟩ := line_lengths hH hp b
  obtain ⟨a,M,q,m,f,hM,hq₀,hqQ,hm,hindices,hne,_,hl,hf,hchar,hbias⟩ :=
    extract_exp (Central.action D v hz) (D := ⟨Real.exp r,(Real.exp_pos _).le⟩)
      (Central.displacement D v hz hD hv) (b := b) hpn hF h _ le_rfl hr hq le_rfl
      (hexp.trans (by linarith only [hgap]))
  have hr43 : r ≤ verticalSize u := by change r ≤ 43*r; linarith
  have he : u ≤ verticalSize u := hur.trans hr43
  let U : D.Niltest StepDrop.wt :=
    { orbit := g, observable := f, normBound := 1, lipBound := Q,
      norm_le := hf, lipschitz := hl }
  have hU : U.ComplexityLE (verticalSize u) := by
    refine ⟨hD.mono _ he,?_⟩
    change Real.log (2 + ((1:ℝ≥0):ℝ) + ((Q:ℝ≥0):ℝ)) ≤ _
    simp only [NNReal.coe_one,NNReal.coe_natCast]
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact (by linarith only [Real.add_one_le_exp u,hu,hQ,hbig] :
      2+1+(Q:ℝ) ≤ Real.exp r).trans (Real.exp_le_exp.mpr hr43)
  have hi (i : ℕ) (h : i < M) := (hindices i h).trans_le hlen
  have ha : a ≤ H := by simpa using (hi 0 hM).le
  have hm' : M ≤ H := not_lt.mp (fun h' =>
    ((Nat.le_mul_of_pos_left H hq₀).trans (Nat.le_add_left _ a)).not_gt (hi H h'))
  have hb : StepDrop.Bias D U a q M (verticalSize u) := by
    refine (Real.exp_le_exp.mpr (by change -(43*r) ≤ -(41*r); linarith)).trans ?_
    simpa only [U,h,RationalFilteredNilmanifold.Niltest.eval,OrbitNet.point,Nat.cast_add,
      Nat.cast_mul] using hbias
  have hmax : (H:ℝ) ≤ Real.exp (verticalSize u) * H :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))
  obtain ⟨K,hsize,havoid,hfactor⟩ :=
    crit D w hw U a q M (verticalSize u) H (by linarith) hU hroom
      (by simpa using (Nat.cast_le.mpr ha).trans hmax) hq₀
      ((Nat.cast_le.mpr hqQ).trans (hQ.trans (Real.exp_le_exp.mpr he)))
      ((line_exp hr hH hp b).trans hm) ((Nat.cast_le.mpr hm').trans hmax) hb
  exact ⟨K,hsize,avoid_line v hz havoid hne hchar,hfactor⟩

end Chowla.LocalLift
end
end

-- Chowla.Transport.Envelope
/-! # A single cap and an arbitrary accuracy for all trajectories -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H D P T W X c m A R : ℕ} {N : ℝ}

lemma Controlled.enlarge {G : Subgroup (Orbit F.realification)}
    (h : Controlled (progression F.realification) G (Quality F e N D)
      (Quality F e (P*N) A) (Quality F e N R) P (T*X) c m)
    (hx : 0 < X) (ha : A ≤ X) (hr : R ≤ X) (hc : c ≤ X) (hm : m ≤ X) :
    Controlled (progression F.realification) G (Quality F e N D)
      (Quality F e (P*N) X) (Quality F e N X) P T 1 X := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g
  refine ⟨E,hE,?_,S,hS.trans hm,?_,?_⟩
  · rw [one_mul]
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [← mul_assoc, mul_comm X T]
    exact he.trans (Nat.mul_le_mul_right _ hc)
  · intro z hz
    exact ⟨(hs z hz).1.mono ha, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z,hz,hl,hr',ht⟩ := hrow p hp he b a r har hg
    exact ⟨z,hz,hl,hr',ht.mono hr⟩

variable [Fintype ι] {C K : ℕ}

theorem Target.factor_of_operations (A : Target F) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hF : ∀ j, Spanned e H (F.layer j)) (hA : ∀ j, Spanned e H (A.space j))
    (h : Operations F e (productCap C K (Fintype.card ι) H))
    (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P (T*X) W)
    (hx : 0 < X) (he : envelope s C K (Fintype.card ι) H D ≤ X)
    (hN : 1 ≤ N) (hw : W < P) (hsmall : ((2:ℝ)^s + 1)*W*(X:ℝ)^2 < N) :
    Controlled (progression F.realification) A.real.group
      (Quality F e N D) (Quality F e (P*N) X) (Quality F e N X) P T 1 X := by
  simp only [envelope, max_le_iff] at he
  refine (A.descent hs hH hF hA h hr hN hw ?_).enlarge hx he.1.2 he.2.1
    he.2.2.1 he.2.2.2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr he.1.1) _) (by positivity)) hsmall

def cap (B : ℕ) (p : ℝ) := ⌈Real.exp ((p+B)^B)⌉₊

lemma cap_pos (B : ℕ) (p : ℝ) : 0 < cap B p := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem uniform_room (s C K : ℕ) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ u : ℝ, 0 ≤ u → ∀ d H D : ℕ, (d:ℝ) ≤ u →
      (H:ℝ) ≤ Real.exp u → (D:ℝ) ≤ Real.exp u →
      ∀ P : ℕ, 2^((T*cap B u)^w) ≤ P →
        envelope s C K d H D ≤ cap B u ∧ (T*cap B u)^w < P ∧
        ∀ j, 0 < j → j ≤ s → Recurs j P (T*cap B u) ((T*cap B u)^w) := by
  obtain ⟨w,hw,hrec⟩ := prime_recurrence_uniform s
  obtain ⟨B,hB,hcost⟩ := envelope_bound s C K
  obtain ⟨T₀,h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B,w,hB,hw,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu d H D hd hh hb P hp
  have hcap : envelope s C K d H D ≤ cap B u :=
    Nat.cast_le.mp ((hcost u hu d H D hd hh hb).trans (Nat.le_ceil _))
  exact ⟨hcap, Nat.lt_two_pow_self.trans_le hp,
    h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Room
/-! # Converting the transport scales to the lower log-P condition -/

noncomputable section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

lemma Cost.cap (B : ℕ) : Cost (fun u => Transport.cap B u.p) := by
  refine ⟨(Polynomial.X + Polynomial.C B)^B + 1, fun u => ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom]
  exact ceil_exp_le_exp_add_one (pow_nonneg (add_nonneg u.hp (Nat.cast_nonneg _)) _)

lemma Cost.exp : Cost (fun u => ⌈Real.exp u.p⌉₊) := by
  refine ⟨Polynomial.X + 1, fun u => ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  exact ceil_exp_le_exp_add_one u.hp

def repeatCount (R : ℕ) (u : ℝ) := R + ⌈Real.exp u⌉₊

def roomSize (s w R B : ℕ) (u : ℝ) :=
  let X := cap B u
  let W := (repeatCount R u * X)^w
  X + W + ((2^s+1)*W*X^2) + 1

lemma room_cost (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      ((roomSize s w R B u : ℕ):ℝ)^20 ≤ Real.exp ((u+C)^C) := by
  have hX := Cost.cap B
  have hW := (((Cost.const R).add Cost.exp).mul hX).pow w
  have hr : Cost (fun v => roomSize s w R B v.p) :=
    ((hX.add hW).add (((Cost.const (2^s+1)).mul hW).mul (hX.pow 2))).add (Cost.const 1)
  obtain ⟨C,hC,h⟩ := (hr.pow 20).bound
  refine ⟨C,hC,?_⟩
  intro u hu
  let v : Data := ⟨0,0,0,u,hu,by simpa using hu,by simp [Real.exp_nonneg],by simp [Real.exp_nonneg]⟩
  rw [← Nat.cast_pow]
  exact h v

lemma two_pow_of_le_log {P W : ℕ} (hw : 0 < W) (hl : (W:ℝ) ≤ Real.log P) :
    2^W ≤ P := by
  have hp : 0 < (P:ℝ) := by
    by_contra! hn
    have hp := le_antisymm hn (Nat.cast_nonneg _)
    rw [hp,Real.log_zero] at hl
    exact (Nat.cast_pos.mpr hw).not_ge hl
  have h : (2:ℝ)^W ≤ P := by
    calc
      _ ≤ Real.exp 1 ^ W :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ = Real.exp W := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hp)
  exact_mod_cast h

lemma finite_room (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P → Real.exp ((u+C)^C) ≤ H₀ →
      cap B u ≤ cap C u ∧ 2^((repeatCount R u*cap B u)^w) ≤ P ∧ 1 ≤ (H:ℝ) ∧
      ((2:ℝ)^s+1)*((repeatCount R u*cap B u : ℕ):ℝ)^w*(cap B u:ℝ)^2 < H := by
  obtain ⟨C,hC,h⟩ := room_cost s w R B
  refine ⟨C,hC,?_⟩
  intro u hu P H₀ H hH hl he
  let X := cap B u
  let W := (repeatCount R u*X)^w
  let Y := roomSize s w R B u
  have hX : 0 < X := cap_pos _ _
  have hT : 0 < repeatCount R u := (show 0 < ⌈Real.exp u⌉₊ from one_le_ceil_exp u).trans_le (Nat.le_add_left _ _)
  have hW : 0 < W := pow_pos (Nat.mul_pos hT hX) w
  have hY : Y = X + W + (2^s+1)*W*X^2 + 1 := rfl
  have hy : Y ≤ Y^20 := le_self_pow₀ (by omega) (by decide)
  have hb : Y^20 ≤ cap C u :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow]; exact (h u hu).trans (Nat.le_ceil _))
  have h₀ : (Y:ℝ)^20 ≤ H₀ := (h u hu).trans he
  have h₁ : Y^20 ≤ H₀ := by exact_mod_cast h₀
  have h₂ : (Y:ℝ) ≤ Real.log P := by
    have h' := Real.rpow_le_rpow (by positivity) h₀ (show 0 ≤ (1/20:ℝ) by norm_num)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), show ((20:ℕ):ℝ)*(1/20) = 1 by
      norm_num, Real.rpow_one] at h'
    exact h'.trans hl
  refine ⟨(show X ≤ Y by omega).trans (hy.trans hb),
    two_pow_of_le_log hW ((Nat.cast_le.mpr (show W ≤ Y by omega)).trans h₂), ?_, ?_⟩
  · exact_mod_cast (show 1 ≤ H by omega)
  · have : (2^s+1)*W*X^2 < H := by omega
    unfold W X at this
    exact_mod_cast this

end Chowla.Transport
end
end

-- Chowla.Transport.Products
/-! # Effective BCH bounds for the two kinds of factors -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s D q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a r : Orbit F.realification} {N : ℝ}

abbrev wrap (F : NilpotentLieFiltration L s) :=
  F.realification.polynomialOrbitCoordinates (fun _ : Unit => 1)

lemma wrapped_slow (hN : 0 < N) :
    Slow F e N D a ↔
      F.PolynomialSlowBound e (fun _ : Unit => 1) (fun _ => N) D (wrap F a) :=
  slow_iff hN

lemma wrapped_grid :
    Gridded F e q r ↔
      F.PolynomialRationalGrid e (fun _ : Unit => 1) q (wrap F r) := by
  rw [NilpotentLieFiltration.PolynomialRationalGrid, grid_iff]
  exact ⟨fun h z => h z.1 z.2, fun h α i => h (α,i)⟩

lemma Gridded.multiple {m : ℕ} (h : Gridded F e q r) (hq : 0 < q) (hm : q ∣ m) :
    Gridded F e m r :=
  wrapped_grid.mpr (F.polynomialRationalGrid_of_dvd e _ hq hm _ (wrapped_grid.mp h))

theorem operations_exist (s : ℕ) :
    ∃ C K : ℕ, ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ),
      (∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) →
      ∀ H : ℕ, 1 ≤ H → (∀ i j k, RationalHeightLE (e.repr ⁅e i,e j⁆ k) H) →
        Operations F e (productCap C K (Fintype.card ι) H) := by
  obtain ⟨C,_,hC⟩ := NilpotentLieFiltration.exists_polynomial_slow_product_bound s 1 2
  obtain ⟨K,_,hK⟩ := NilpotentLieFiltration.exists_polynomial_rational_product_bound s 2
  refine ⟨C,K,?_⟩
  intro L ι _ _ _ F e ω he H hH hb
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  swap
  · intro N D P p x y hN hP hp b h
    exact h.progression hN hP hp b
  intro N D a r x y hN h₁ h₂
  let w := fun _ : Unit => (1:ℕ)
  let p := parameter (Fintype.card ι) H D
  obtain ⟨hp, hd, hh, hd₂, hd₁⟩ := parameter_bounds (Fintype.card ι) H D
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hu : (Fintype.card Unit:ℝ) ≤ p := by simpa using hp
  have hw : ∀ i, 0 < w i := fun _ => Nat.zero_lt_one
  obtain ⟨ha,q,hq,hqd,hr⟩ := h₁
  obtain ⟨hx,l,hl,hld,hy⟩ := h₂
  constructor
  · have hbound {g : Orbit F.realification} (hs : Slow F e N D g) :
        F.PolynomialSlowBound e w (fun _ => N) (Real.exp ((p+2)^1)) (wrap F g) :=
      F.polynomialSlowBound_mono e w (fun _ => N) (fun _ => hN)
        (hd₁.trans (Real.exp_le_exp.mpr (show p ≤ (p+2)^1 by rw [pow_one]; linarith)))
        _ ((wrapped_slow hN).mp hs)
    have h := hC F e ω he w hw H p hH hp' hd hu hh hb (fun _ => N) (fun _ => hN)
      [wrap F a, wrap F x] le_rfl (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hbound ha
        · exact hbound hx)
    simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul] at h
    apply (wrapped_slow hN).mpr
    apply F.polynomialSlowBound_mono e w (fun _ => N) (fun _ => hN) _ _ h
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans (le_max_right _ _)))
  · have hql : ((q*l:ℕ):ℝ) ≤ Real.exp p := by
      apply le_trans _ hd₂
      exact_mod_cast (show q*l ≤ D^2 by rw [sq]; exact Nat.mul_le_mul hqd hld)
    obtain ⟨m,hm,hmp,_,hmul⟩ := hK F e ω he w hw H p hH hp' hd hu hh hb (q*l)
      (Nat.mul_pos hq hl) hql
    have h := hmul [wrap F y, wrap F r] le_rfl (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact wrapped_grid.mp (hy.multiple hl (dvd_mul_left _ _))
      · exact wrapped_grid.mp (hr.multiple hq (dvd_mul_right _ _)))
    simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul] at h
    refine ⟨m,hm,?_,wrapped_grid.mpr h⟩
    exact (Nat.cast_le.mp (hmp.trans (Nat.le_ceil _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Chowla.Transport
end
end

-- Chowla.Pair.Children
noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

abbrev Paths {V : Type} [LieRing V] [LieAlgebra ℚ V]
    (F : NilpotentLieFiltration V s) := Transport.Orbit F.realification

def subgroupPaths (D : RationalFilteredNilmanifold L s d) (K : LieSubalgebra ℚ L) :
    Paths (D.filtration.restrictLieSubalgebra K) →* Paths D.filtration :=
  Direct.projectOrbit (D.filtration.restrictLieSubalgebra K) D.filtration
    K.incl (fun _ _ h => h)

/-- The extensions can depend on the prime and the row. The quality
parameter may also vary, provided the logarithmic bound is uniform. -/
def Realizes (A : Data D B π (k+1) u) (P H : ℕ)
    (new : Transport.Bound (Paths D.filtration))
    (z : Paths B.filtration × Paths B.filtration) : Prop :=
  ∀ p ∈ Law.primes P, ∀ (b : Fin p) (a r : Paths D.filtration), new a r →
    A.orbit.π a = progression B.filtration.realification p b z.1 →
    A.orbit.π r = progression B.filtration.realification p b z.2 →
    ∃ a' r', A.orbit.π a' = z.1 ∧ A.orbit.π r' = z.2 ∧ A.affine.line b a' = a ∧
      (∀ j, A.orbit.read (A.affine.line b r') j = A.orbit.read r j) ∧
      ∃ X : ℕ, (X:ℝ) ≤ Real.exp u ∧ Quality D.filtration D.basis (↑(P*H)) X a' r'

/-- A single global child for one denominator, with a fixed trajectory
group and an arbitrary new readout space. -/
def LatticeChild {J : Type} [Group J] (A : Data D B π (k+1) u)
    (ι : J →* Paths D.filtration) (g : Paths B.filtration) (P H Q Q' m : ℕ) (q : ℝ) : Prop :=
  ∃ (Y : Type) (R : Orbit (Paths B.filtration) J Y),
    (∀ t, R.π t = A.orbit.π (ι t)) ∧
    (∀ p : ℕ, ∀ b : Fin p, A.affine.Row ι R b) ∧
    Ranked s k P H q (R.problem (progression B.filtration.realification) g (P*H) Q') ∧
    ∀ a r : Paths D.filtration,
      D.filtration.PolynomialSlowBound D.basis Freeze.wt (fun _ => (↑(P*H))) (Real.exp u)
        (Freeze.orbitCoord D a) →
      D.filtration.PolynomialRationalGrid D.basis Freeze.wt m (Freeze.orbitCoord D r) →
      Pulls A.orbit ι R (P*H) Q Q' a r

/-- Fix all the children first, indexed by positive integers up to the
exponential budget. Each row uses its actual grid denominator. -/
theorem children_of_denominators {J : Type} [Group J] (A : Data D B π (k+1) u)
    (ι : J →* Paths D.filtration) (g : Paths B.filtration)
    (z : Paths B.filtration × Paths B.filtration)
    (new : Transport.Bound (Paths D.filtration)) (hε : 0 ≤ ε)
    (hN : 0 < P*H) (realize : Realizes A P H new z)
    (child : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Real.exp u →
      LatticeChild A ι (rem g z) P H Q Q' m q) :
    A.orbit.Children (progression B.filtration.realification) g (P*H) Q P ι
      new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  classical
  let I := Fin ⌊Real.exp u⌋₊
  have hi (i : I) := child (i.val+1) (Nat.succ_pos _)
    ((Nat.cast_le.mpr i.isLt).trans (Nat.floor_le (Real.exp_pos u).le))
  unfold LatticeChild at hi
  choose Y R hproj hrow hrank hpull using hi
  have hw : Fintype.card I ≤ ⌈Real.exp u⌉₊ := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le (α := ℝ)).mp
      ((Nat.floor_le (Real.exp_pos u).le).trans (Nat.le_ceil _))
  refine Orbit.Affine.children A.affine hε hw R hproj (fun p _ b i => hrow i p b)
    hrank ?_
  intro p hp b a r hnew ha hr
  obtain ⟨a',r',ha',hr',hl,hc,X,hX,hs,m,hm,hm',hg⟩ := realize p hp b a r hnew ha hr
  have hm₀ := Nat.le_floor ((Nat.cast_le.mpr hm').trans hX)
  let i : I := ⟨m-1,by omega⟩
  have hg' : D.filtration.PolynomialRationalGrid D.basis Freeze.wt (i.val+1)
      (Freeze.orbitCoord D r') := by
    rw [show i.val+1 = m by exact Nat.sub_add_cancel hm]
    exact Transport.wrapped_grid.mp hg
  refine ⟨a',r',ha',hr',hl,hc,i,hpull i a' r' ?_ hg'⟩
  have hn : 0 < (↑(P*H):ℝ) := Nat.cast_pos.mpr hN
  exact D.filtration.polynomialSlowBound_mono D.basis Freeze.wt (fun _ => (↑(P*H)))
    (fun _ => hn) hX _ ((Transport.wrapped_slow hn).mp hs)

end Chowla.LocalLift
end
end

-- Chowla.Transport.CoefficientMaps
/-! # Coefficientwise rational linear maps of trajectories

The map may depend on the degree. One denominator is cleared across all
degrees and both bases simultaneously. No bound is imposed on rational
numerators. The maps need not preserve brackets. -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t D H q : ℕ} {F : NilpotentLieFiltration L s} {B : NilpotentLieFiltration M t}
    {e : Basis ι ℚ L} {f : Basis κ ℚ M}
    {a r : Orbit F.realification} {x y : Orbit B.realification} {N : ℝ}

/-- Definitionally the coefficient bounds on the full orbit logarithms,
including the constant term. -/
lemma Quality.presentation (hN : 0 < N) :
    Quality F e N D a r ↔
    (∀ α i, |(e.baseChange ℝ).repr (coefficients a.log α) i| ≤
      (D:ℝ) / monomialScale (fun _ : Unit => N) α) ∧
    ∃ q, 0 < q ∧ q ≤ D ∧ ∀ α,
      (fun i => (e.baseChange ℝ).repr (coefficients r.log α) i) ∈ realDenominatorGrid q := by
  unfold Quality Gridded realCoords
  rw [slow_iff hN]
  simp only [grid_iff, realCoords]

def mapCap (s d m H D : ℕ) := max (d*H*D) (H^((s+1)*(d*m))*D)

def ByDegree (S : ℕ → L →ₗ[ℚ] M) (a : Orbit F.realification)
    (x : Orbit B.realification) :=
  ∀ α, coefficients x.log α = (S (deg α)).baseChange ℝ (coefficients a.log α)

variable [Fintype ι]

lemma linear_formula (e : Basis ι ℚ L) (f : Basis κ ℚ M) (S : L →ₗ[ℚ] M)
    (v : ℝ ⊗[ℚ] L) (j : κ) :
    realCoords f (S.baseChange ℝ v) j =
      ∑ i, realCoords e v i * (f.repr (S (e i)) j : ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr v]
  unfold realCoords
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.baseChange_apply,
    LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one]

lemma Slow.by_degree (h : Slow F e N D a) (hN : 0 ≤ N) (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hx : ByDegree S a x) : Slow B f N (Fintype.card ι * H * D) x := by
  intro α
  rw [hx]
  by_cases ha : deg α ≤ s
  · have hu := matrix_smooth (fun i k => f.repr (S (deg α) (e i)) k)
      (hs _ ha) (linear_formula e f (S (deg α)) (coefficients a.log α)) le_rfl
      hN (Nat.cast_nonneg _) (h α)
    rw [Nat.cast_mul, Nat.cast_mul]
    exact hu
  · intro i
    rw [a.degreeLE α (lt_of_not_ge ha)]
    simp [realCoords]
    positivity

variable [Fintype κ]

lemma Gridded.by_degree (h : Gridded F e q r) (hq : 0 < q)
    (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hy : ByDegree S r y) :
    ∃ l, 0 < l ∧ l ≤ H^((s+1)*(Fintype.card ι*Fintype.card κ))*q ∧ Gridded B f l y := by
  let m : Fin (s+1) × ι × κ → ℚ := fun z => f.repr (S z.1.val (e z.2.1)) z.2.2
  refine ⟨arrayDenominator m * q, Nat.mul_pos (arrayDenominator_pos _) hq, ?_, ?_⟩
  · apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod, Fintype.card_fin] using arrayDenominator_le m
      (H := H) (fun z => (hs z.1.val (Nat.le_of_lt_succ z.1.isLt) z.2.1 z.2.2).2)
  · intro α k
    rw [hy]
    by_cases ha : deg α ≤ s
    · rw [linear_formula e f, Finset.mul_sum, Nat.cast_mul]
      apply Whole.sum
      intro i _
      convert (h α i).mul (array_whole m (⟨deg α,Nat.lt_succ_of_le ha⟩,i,k)) using 1
      dsimp only [m]
      ring
    · rw [r.degreeLE α (lt_of_not_ge ha)]
      simp [realCoords, Whole.zero]

theorem Quality.by_degree (h : Quality F e N D a r) (hN : 0 ≤ N) (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hx : ByDegree S a x) (hy : ByDegree S r y) :
    Quality B f N (mapCap s (Fintype.card ι) (Fintype.card κ) H D) x y := by
  obtain ⟨ha,q,hq,hd,hr⟩ := h
  obtain ⟨l,hl,hld,hg⟩ := hr.by_degree hq S hs hy
  exact ⟨(ha.by_degree hN S hs hx).mono (le_max_left _ _), l, hl,
    hld.trans ((Nat.mul_le_mul_left _ hd).trans (le_max_right _ _)), hg⟩

theorem Quality.rebase (h : Quality F e N D a r) (hN : 0 ≤ N)
    (b : Basis κ ℚ L) (hb : ∀ i k, RationalHeightLE (b.repr (e i) k) H) :
    Quality F b N (mapCap s (Fintype.card ι) (Fintype.card κ) H D) a r := by
  apply h.by_degree hN (fun _ => LinearMap.id) (fun _ _ => hb)
  · intro α
    simp
  · intro α
    simp

end Chowla.Transport
end
end
