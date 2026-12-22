import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C076OAI

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Vertical.Summand
/-! # Extracting one summand from a uniformly approximated average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

variable {Ω J : Type*} [Fintype J] {S : Finset Ω} {δ M : ℝ}

theorem one_norm (S : Finset Ω) (g : Ω → ℂ) :
    ‖finiteCorrelation S (fun _ => 1) g‖ = ‖𝔼 t ∈ S, g t‖ := by
  have h : (𝔼 t ∈ S, star (g t)) = star (𝔼 t ∈ S, g t) := by
    simp [Finset.expect, star_sum]
  simp only [finiteCorrelation, one_mul, h, norm_star]

theorem biased_summand (hS : S.Nonempty) (f : Ω → ℂ) (v : J → Ω → ℂ)
    (hδ : 0 < δ) (hM : 0 < M) (hcard : (Fintype.card J : ℝ) ≤ M)
    (herr : ∀ t ∈ S, ‖(∑ j, v j t) - f t‖ ≤ δ / 2)
    (hbias : δ ≤ ‖𝔼 t ∈ S, f t‖) :
    ∃ j, δ / (2*M) ≤ ‖𝔼 t ∈ S, v j t‖ := by
  have h := exists_correlating_summand hS (fun _ => 1) f v hδ hM hcard
    (fun _ _ => by simp) herr
  simpa only [one_norm] using h (by rwa [one_norm])

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Top
/-! # Quantitative top-layer selection with a prescribed transformation law -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

open scoped TensorProduct

theorem top_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
    p + 1 + verticalDecompositionBudget (p + 1) ≤ (p+C)^C := by
  obtain ⟨a,_,ha⟩ := exists_verticalDecompositionBudget_bound
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + 1 + (Polynomial.X + 1 + Polynomial.C a)^a)
  refine ⟨C,hC,fun p hp => ?_⟩
  exact (add_le_add le_rfl (ha (p+1) (by linarith))).trans
    (by simpa [Polynomial.eval₂_pow] using hcost p hp)

theorem half_inv_budget (p : ℝ) :
    (Real.exp (-p)/2)⁻¹ ≤ Real.exp (p+1) := by
  rw [inv_div,Real.exp_neg,div_inv_eq_mul,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)

theorem select_top {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : p + 1 + q ≤ r)
    (S : Finset (Unit → ℤ)) (hs : S.Nonempty) (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖)
    {J : Type*} [Fintype J] (η : J → L →ₗ[ℚ] ℚ) (V : J → D.Niltest (fun _ : Unit => 1))
    (hcard : (Fintype.card J : ℝ) ≤ Real.exp q)
    (hh : ∀ j i, rationalLogHeight (η j (D.basis i)) ≤ q)
    (hV : ∀ j, (V j).ComplexityLE (p+1) ∧ (V j).orbit = T.orbit)
    (hη : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (V j).observable (z • x) =
        character ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x)
    (hz : ∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
      ∀ j x, (V j).observable (z • x) = c*(V j).observable x)
    (herr : ∀ x, ‖(∑ j, (V j).eval x) - T.eval x‖ ≤ Real.exp (-p)/2) :
    ∃ (U : D.Niltest (fun _ : Unit => 1)) (ξ : L →ₗ[ℚ] ℚ),
      U.orbit = T.orbit ∧ U.ComplexityLE r ∧
      (∀ i, rationalLogHeight (ξ (D.basis i)) ≤ r) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        U.observable (z • x) =
          character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
        ∀ x, U.observable (z • x) = c*U.observable x) ∧
      Real.exp (-r) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨j,hj⟩ := biased_summand hs T.eval (fun j => (V j).eval) (Real.exp_pos (-p))
    (Real.exp_pos q) hcard (fun x _ => herr x) hbias
  refine ⟨V j, η j, (hV j).2, (hV j).1.mono (by linarith),
    (fun i => (hh j i).trans (show q ≤ _ by linarith)), hη j, fun z c h => hz z c h j, ?_⟩
  refine le_trans ?_ hj
  rw [le_div_iff₀ (by positivity)]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (-r) * (Real.exp 1 * Real.exp q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Native
/-! # Top-layer frequency extraction preserving every existing equivariance -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

open scoped TensorProduct

/-- A biased test on any nonempty finite set of integers admits a biased
top-layer component with the same orbit. Every existing transformation
law, in particular the character on a designated central line, survives. -/
theorem top_frequency :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
      Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
      ∃ (U : D.Niltest (fun _ : Unit => 1)) (η : L →ₗ[ℚ] ℚ),
        U.orbit = T.orbit ∧ U.ComplexityLE ((p+C)^C) ∧
        (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p+C)^C) ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
          U.observable (z • x) =
            character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
        (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
          ∀ x, U.observable (z • x) = c*U.observable x) ∧
        Real.exp (-((p+C)^C)) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨C,hC,hcost⟩ := top_budget
  refine ⟨C,hC,?_⟩
  intro L _ _ s d _ _ _ _ D T p hp ht S hs hbias
  obtain ⟨J,inst,η,V,hcard,hh,hV,hη,_,hz,_,herr⟩ :=
    T.exists_controlled_vertical_decomposition (by linarith : 0 ≤ p+1)
      (ht.mono (by linarith)) (Real.exp (-p)/2) (by positivity) (half_inv_budget p)
  exact select_top D T hp (verticalDecompositionBudget_nonneg (by linarith : 0 ≤ p+1))
    (hcost p hp) S hs hbias η V hcard hh hV hη hz herr

end ArrayChowla.Vertical
end
end

-- Chowla.Abelian.Parts
/-! # A initial segment form of discrete summation by parts

A smooth multiplier of bounded variation can be removed on one initial segment.
We use the same estimate both for the recursive inverse Weyl bound and
to remove the smooth remainder from a synchronized logarithmic phase.
-/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Abelian

theorem prefix_of_variation (a v : ℕ → ℂ) (N : ℕ) {V : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ 1)
    (hV : ∑ i ∈ range N, ‖v (i+1) - v i‖ ≤ V) :
    ∃ m ≤ N, ‖∑ i ∈ range N, v i * a i‖ ≤
      (1+V) * ‖∑ i ∈ range m, a i‖ := by
  let A (m : ℕ) := ∑ i ∈ range m, a i
  obtain ⟨m,hm,hmax⟩ := exists_max_image (range (N+1)) (fun m => ‖A m‖)
    (nonempty_range_iff.mpr (by omega))
  have hbound (j : ℕ) (hj : j ≤ N) : ‖A j‖ ≤ ‖A m‖ :=
    hmax j (mem_range.mpr (by omega))
  refine ⟨m,Nat.le_of_lt_succ (mem_range.mp hm),?_⟩
  have hparts := sum_range_by_parts v a N
  simp only [smul_eq_mul] at hparts
  rw [hparts, add_mul, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (hbound N le_rfl)
  calc
    _ ≤ ∑ i ∈ range (N-1), ‖(v (i+1)-v i) * A (i+1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (N-1), ‖v (i+1)-v i‖ * ‖A m‖ := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound _ (by have := mem_range.mp hi; omega))
        (norm_nonneg _)
    _ ≤ V * ‖A m‖ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hV) (norm_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _

theorem prefix_interval (a v : ℕ → ℂ) {l r : ℕ} {V : ℝ} (hl : l ≤ r)
    (hv : ∀ n, ‖v n‖ ≤ 1)
    (hV : ∑ i ∈ range (r-l), ‖v (l+(i+1)) - v (l+i)‖ ≤ V) :
    ∃ t, l ≤ t ∧ t ≤ r ∧ ‖∑ i ∈ Ico l r, v i * a i‖ ≤
      (1+V) * ‖∑ i ∈ Ico l t, a i‖ := by
  obtain ⟨m,hm,he⟩ := prefix_of_variation (fun i => a (l+i)) (fun i => v (l+i))
    (r-l) (fun i => hv _) hV
  refine ⟨l+m,by omega,by omega,?_⟩
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact he

end ArrayChowla.Abelian
end
end

-- Chowla.Abelian.Residues
/-! # Choosing a large residue sum

Reducing a weighted sum to one progression costs at most its period.
Keeping the initial point of the progression explicit lets the inverse
Weyl estimate control the leading coefficient without interpolation.
-/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Abelian

def runs (N d a : ℕ) := if a < N then (N-1-a)/d + 1 else 0

variable {N d a j : ℕ} {B : ℝ} {ψ f : ℕ → ℂ}

lemma mem_runs (hd : 0 < d) :
    j < runs N d a ↔ a + d*j < N := by
  rw [runs]
  split
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd,Nat.mul_comm j]
    omega
  · omega

lemma runs_le (hd : 0 < d) : runs N d a ≤ N := by
  by_contra! h
  have hm := (mem_runs hd).mp h
  have ht := Nat.le_mul_of_pos_left N hd
  omega

lemma class_eq (hd : 0 < d) (ha : a < d) (hp : Function.Periodic ψ d) (f : ℕ → ℂ) :
    (∑ n ∈ range N with n % d = a, ψ n * f n) =
      ψ a * ∑ j ∈ range (runs N d a), f (a+d*j) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => a+d*j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_runs hd).mp (mem_range.mp hj)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have he : a + d*(n/d) = n := by rw [← h₂,Nat.mod_add_div]
    exact ⟨n/d,mem_range.mpr ((mem_runs hd).mpr (by rw [he];exact mem_range.mp h₁)),he⟩
  · intro j _
    have hp' : ψ (a+d*j) = ψ a := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm j] using hp.nsmul j a
    rw [hp']

theorem norm_unit_sum (hf : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum fun n _ => hf n
    _ = _ := by simp

theorem large_class (hd : 0 < d) (hdB : (d:ℝ) ≤ B)
    (hp : Function.Periodic ψ d) (hu : ∀ n, ‖ψ n‖ ≤ 1) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hs : (N:ℝ) ≤ B * ‖∑ n ∈ range N, ψ n * f n‖) :
    ∃ a < d, ∃ L ≤ N, (N:ℝ) ≤ B^2 * L ∧
      (L:ℝ) ≤ B^2 * ‖∑ j ∈ range L, f (a+d*j)‖ := by
  have hb := (Nat.cast_nonneg d : (0:ℝ) ≤ d).trans hdB
  let G (a : ℕ) := ‖∑ j ∈ range (runs N d a), f (a+d*j)‖
  obtain ⟨a,ha,hmax⟩ := exists_max_image (range d) G (nonempty_range_iff.mpr hd.ne')
  have hs' : (N:ℝ) ≤ B^2 * G a := by
    have he := sum_fiberwise_of_maps_to (s := range N) (t := range d)
      (g := fun n => n % d) (fun n _ => mem_range.mpr (Nat.mod_lt n hd))
      (fun n => ψ n * f n)
    refine hs.trans ?_
    rw [← he,sq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    calc
      _ ≤ ∑ t ∈ range d, ‖∑ n ∈ range N with n % d = t, ψ n * f n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _t ∈ range d, G a := by
        refine sum_le_sum fun t ht => ?_
        rw [class_eq hd (mem_range.mp ht) hp,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hu t)).trans (hmax t ht)
      _ = (d:ℝ) * G a := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdB (norm_nonneg _)
  exact ⟨a,mem_range.mp ha,_,runs_le hd,hs'.trans (mul_le_mul_of_nonneg_left
    (norm_unit_sum (fun n => hf (a+d*n)) _) (sq_nonneg B)),(Nat.cast_le.mpr
      (runs_le hd)).trans hs'⟩

end ArrayChowla.Abelian
end
end

-- Chowla.Horizontal.Slow
/-! # Slowing a filtration for a bounded-degree logarithm

Dividing the layer index by a fixed integer (rounded up) preserves the
Lie-bracket condition. The corresponding nilmanifold uses exactly the
same basis and lattice. This lets us lift arbitrary low-degree polynomials
into the resulting model without adapting their individual coefficients.
-/

noncomputable section

open OAI.Erdos3 Module
open scoped TensorProduct
namespace ArrayChowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

def level (t i : ℕ) : ℕ := i.pred / (t+1) + 1

theorem level_le {t i j : ℕ} (hj : 0 < j) : level t i ≤ j ↔ i ≤ j*(t+1) := by
  rw [level,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega)]
  have h := Nat.mul_pos hj (show 0 < t+1 by omega)
  cases i <;> simp only [Nat.pred_zero,Nat.pred_succ] <;> omega

theorem level_add (t i j : ℕ) : level t (i+j) ≤ level t i + level t j := by
  have h (i : ℕ) : 0 < level t i := Nat.succ_pos _
  have e (i : ℕ) := (level_le (t := t) (i := i) (h i)).mp le_rfl
  rw [level_le (Nat.add_pos_left (h i) _),add_mul]
  exact Nat.add_le_add (e i) (e j)

def slow (F : NilpotentLieFiltration L s) (t : ℕ) :
    NilpotentLieFiltration L (s*(t+1)) where
  layer i := F.layer (level t i)
  antitone _ _ h := F.antitone (Nat.succ_le_succ
    (Nat.div_le_div_right (Nat.pred_le_pred h)))
  one_eq_top := by simpa [level] using F.one_eq_top
  lie_mem {i j _ _} ha hb := F.antitone (level_add t i j) (F.lie_mem ha hb)
  terminal := by simpa [level] using F.terminal

theorem slow_top (F : NilpotentLieFiltration L s) {t i : ℕ} (hi : i ≤ t+1) :
    (slow F t).layer i = ⊤ := by
  apply top_unique
  rw [← F.one_eq_top]
  exact F.antitone ((level_le Nat.one_pos).mpr (by simpa))

def slowModel (D : RationalFilteredNilmanifold L s d) (t : ℕ) :
    RationalFilteredNilmanifold L (s*(t+1)) d where
  filtration := slow D.filtration t
  basis := D.basis
  layerBasis i := D.layerBasis ⟨i.val / (t+1), by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega), add_mul, one_mul]
    omega⟩
  lattice := D.lattice.map (NilpotentLieBCHGroup.changeStep D.filtration.lowerCentralSeries_eq_bot
    (slow D.filtration t).lowerCentralSeries_eq_bot).toMonoidHom
  grid := D.grid
  grid_pos := D.grid_pos
  inner_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.inner_grid
  outer_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.outer_grid

theorem slowModel_geometry (D : RationalFilteredNilmanifold L s d) (t : ℕ)
    {p : ℝ} (hD : D.GeometryComplexityLE p) :
    (slowModel D t).GeometryComplexityLE p := by
  refine ⟨hD.1,hD.2.1,hD.2.2.1,fun i j k => ?_⟩
  exact hD.2.2.2 ⟨i.val / (t+1), by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega), add_mul, one_mul]
    omega⟩ j k

theorem slowModel_lattice (D : RationalFilteredNilmanifold L s d) (t : ℕ) :
    (slowModel D t).lattice ≤ D.lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (hL := (slowModel D t).filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro g hg
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hg
  exact hx

open Finset

abbrev wt (_ : Unit) := (1 : ℕ)

variable {t : ℕ}

abbrev Log (L : Type*) [AddCommGroup L] [Module ℚ L] := VectorPolynomial Unit ℚ L

abbrev valAt (f : Log L) (n : ℕ) : L :=
  VectorPolynomial.eval (fun _ => (n : ℚ)) f

def atN {F : NilpotentLieFiltration L s} (f : F.PolynomialOrbit wt) (n : ℕ) : F.Group :=
  F.polynomialOrbitEval wt (fun _ => (n : ℤ)) f

@[simp] theorem atN_coord {F : NilpotentLieFiltration L s}
    (f : F.PolynomialOrbit wt) (n : ℕ) : (atN f n).coord = valAt f.log n := by
  simp only [atN,NilpotentLieFiltration.polynomialOrbitEval_coord,Int.cast_natCast,valAt]

abbrev Degree (i : ℕ) (f : Log L) : Prop := VectorPolynomial.DegreeLE wt i f

theorem adapted_slow (F : NilpotentLieFiltration L s) {t : ℕ}
    {f : Log L} (h : Degree t f) : (slow F t).Adapted wt f := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  intro a
  rcases le_or_gt (Finsupp.weight wt a) t with ht | ht
  · rw [slow_top F (Nat.le_succ_of_le ht)]
    trivial
  · rw [h a ht]
    exact Submodule.zero_mem _

theorem adapted_real_slow (F : NilpotentLieFiltration L s) {t : ℕ}
    {f : Log (ℝ ⊗[ℚ] L)} (h : Degree t f) :
    (slow F t).realification.Adapted wt f := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  exact (slow F.realification t |>.adapted_iff_coefficients wt f).mp
    (adapted_slow F.realification h)

theorem degree_mono {f : Log L} (h : Degree s f) (hst : s ≤ t) : Degree t f :=
  fun α hα => h α (hst.trans_lt hα)

theorem degree_add {f g : Log L} (hf : Degree s f) (hg : Degree s g) :
    Degree s (f+g) := by
  intro α hα
  rw [map_add,Finsupp.add_apply,hf α hα,hg α hα,zero_add]

theorem degree_sub {f g : Log L} (hf : Degree s f) (hg : Degree s g) :
    Degree s (f-g) := by
  intro α hα
  rw [map_sub,Finsupp.sub_apply,hf α hα,hg α hα,zero_sub,neg_zero]

def polyLog (s : ℕ) (a : ℕ → L) : Log L :=
  ∑ i ∈ range (s+1), VectorPolynomial.monomial (Finsupp.single () i) (a i)

theorem degree_polyLog (s : ℕ) (a : ℕ → L) : Degree s (polyLog s a) := by
  classical
  intro α hα
  simp only [polyLog,map_sum,Finsupp.finsetSum_apply]
  refine sum_eq_zero (fun i hi => ?_)
  have hn : Finsupp.single () i ≠ α := by
    rintro rfl
    have : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [Finsupp.weight_single,wt,this.not_gt] at hα
  simp [hn]

theorem valAt_polyLog (s : ℕ) (a : ℕ → L) (n : ℕ) :
    valAt (polyLog s a) n = ∑ i ∈ range (s+1), (n:ℚ)^i • a i := by
  unfold valAt polyLog
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by
    rw [VectorPolynomial.eval_monomial,Finsupp.prod_single_index (by simp)])

theorem eq_polyLog {f : Log L} (hf : Degree s f) :
    f = polyLog s (fun i => VectorPolynomial.coefficients f (Finsupp.single () i)) := by
  classical
  apply VectorPolynomial.coefficients.injective
  ext α
  let j := α ()
  have he : Finsupp.single () j = α := by
    apply Finsupp.ext
    intro u
    cases u
    simp [j]
  rw [polyLog,map_sum,Finsupp.finsetSum_apply,sum_eq_single j]
  · simp [he]
  · intro i _ hi
    have hi' : Finsupp.single () i ≠ α := by
      intro h
      apply hi
      exact (Finsupp.single_eq_same.symm.trans (congrArg (fun t : Unit →₀ ℕ => t ()) h))
    simp [hi']
  · intro hj
    have hj' : s < j := Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hj))
    have ha : s < Finsupp.weight wt α := by
      rw [← he]
      simpa [Finsupp.weight_single,wt]
    simp [he,hf α ha]

end ArrayChowla.Horizontal
end

-- Chowla.OrbitReduction.Triangular
/-! # Triangularity for a single lattice correction

We use the filtration by Lie layers on the whole polynomial Lie algebra.
A right correction in layer k affects the logarithm additively in the
quotient by layer k+1, coefficient by coefficient.
-/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace ArrayChowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}

theorem log_mul_remainder (p q : F.PolynomialOrbit w) {k : ℕ}
    (h : ∀ α, coefficients q.log α ∈ F.layer k) (α : σ →₀ ℕ) :
    coefficients (p*q).log α - (coefficients p.log α + coefficients q.log α) ∈
      F.layer (k+1) := by
  let P : NilpotentLieFiltration (VectorPolynomial σ ℚ M) s := F.polynomialFiltration
  have hp : p.log ∈ P.layer 1 := by rw [P.one_eq_top]; exact Submodule.mem_top
  have hq : q.log ∈ P.layer k := h
  have hr := lieBCH_sub_add_mem P.lowerCentralSeries_eq_bot
    (P.layerIdeal (k+1)) p.log q.log (by
      change ⁅p.log, q.log⁆ ∈ P.layer (k+1)
      simpa only [Nat.add_comm 1 k] using P.lie_mem hp hq)
  change (p*q).log - (p.log + q.log) ∈ F.polynomialLayer (k+1) at hr
  simpa only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] using hr α

/-- A monomial in a single adapted direction gives a valid orbit. -/
def shift (F : NilpotentLieFiltration M s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (v : M) (h : v ∈ F.layer (Finsupp.weight w α)) : F.PolynomialOrbit w :=
  polynomialOrbitOfLog (monomial α v)
    ((F.mem_adaptedSubmodule w _).mp (F.monomial_mem_adaptedSubmodule w α h))

@[simp] theorem shift_log (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) :
    (shift F w α v h).log = monomial α v := rfl

theorem eval_shift (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x (shift F w α v h)).coord =
      (α.prod fun i n => x i ^ n) • v := by
  rw [polynomialOrbitEval_coord, shift_log, eval_monomial]
  simp only [Finsupp.prod, ← Int.cast_pow, ← Int.cast_prod, Int.cast_smul_eq_zsmul]

end ArrayChowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Axis
/-! # Reducing one coordinate without changing earlier coordinates -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace ArrayChowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

/-- A sorted basis indexed by layer, with a common step along all axes
contained in the given subgroup. -/
structure Grid (F : NilpotentLieFiltration M s) (b : Basis (Fin d) ℝ M)
    (Γ : Subgroup F.Group) (ω : Fin d → ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  sorted : Monotone ω
  enters : ∀ j (t : ℝ), t • b j ∈ F.layer (ω j)
  zero : ∀ k j, ω j < k → ∀ v ∈ F.layer k, b.repr v j = 0
  step : ∀ (j : Fin d) (n : ℤ), (⟨((n:ℝ)*B) • b j⟩ : F.Group) ∈ Γ

def Same (Γ : Subgroup F.Group) (p q : F.PolynomialOrbit w) : Prop :=
  ∀ x : σ → ℤ, (QuotientGroup.mk (F.polynomialOrbitEval w x p) : F.Group ⧸ Γ) =
    QuotientGroup.mk (F.polynomialOrbitEval w x q)

def coord (b : Basis (Fin d) ℝ M) (p : F.PolynomialOrbit w) (α : σ →₀ ℕ) (j : Fin d) :=
  b.repr (coefficients p.log α) j

omit [Module ℝ M] in
theorem Same.trans {p q r : F.PolynomialOrbit w} (h : Same Γ p q) (h' : Same Γ q r) :
    Same Γ p r := fun x => (h x).trans (h' x)

omit [Module ℝ M] in
theorem Same.refl (Γ : Subgroup F.Group) (p : F.PolynomialOrbit w) :
    Same Γ p p := fun _ => rfl

theorem round_coeff (hB : 0 < B) (t : ℝ) : ∃ z : ℤ, |t + (z:ℝ) * B| ≤ B := by
  refine ⟨-⌊t/B⌋,?_⟩
  rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  have h := (le_div_iff₀ hB).mp (Int.floor_le (t/B))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [(div_lt_iff₀ hB).mp (Int.lt_floor_add_one (t/B))]

namespace Grid

theorem coord_mul (H : Grid F b Γ ω B) (p q : F.PolynomialOrbit w)
    {j i : Fin d} (h : ∀ α, coefficients q.log α ∈ F.layer (ω j))
    (hi : i ≤ j) (α : σ →₀ ℕ) :
    coord b (p*q) α i = coord b p α i + coord b q α i := by
  have hz := H.zero (ω j + 1) i (Nat.lt_succ_of_le (H.sorted hi))
    _ (log_mul_remainder p q h α)
  rw [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at hz
  exact sub_eq_zero.mp hz

theorem same_shift (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (z : ℤ) (α : σ →₀ ℕ)
    (hv : ((z:ℝ)*B) • b j ∈ F.layer (Finsupp.weight w α)) :
    Same Γ (p * shift F w α (((z:ℝ)*B) • b j) hv) p := by
  intro x
  rw [map_mul]
  apply QuotientGroup.mk_mul_of_mem
  let m := α.prod fun i n => x i ^ n
  have he : F.polynomialOrbitEval w x (shift F w α (((z:ℝ)*B) • b j) hv) =
      (⟨(((m*z:ℤ):ℝ)*B) • b j⟩ : F.Group) := by
    apply NilpotentLieBCHGroup.ext
    rw [eval_shift]
    change m • (((z:ℝ)*B) • b j) = (((m*z:ℤ):ℝ)*B) • b j
    rw [← Int.cast_smul_eq_zsmul ℝ m, Int.cast_mul, mul_assoc, mul_smul (m:ℝ)]
  rw [he]
  exact H.step _ _

/-- One correction controls one monomial in a chosen coordinate.
It preserves all earlier coordinates and all other monomials in this one. -/
theorem move (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (α : σ →₀ ℕ) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ |coord b q α j| ≤ B ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ≠ α) → coord b q β i = coord b p β i := by
  classical
  by_cases hw : Finsupp.weight w α ≤ ω j
  · obtain ⟨z,hz⟩ := round_coeff H.pos (coord b p α j)
    let v := ((z:ℝ)*B) • b j
    have hv : v ∈ F.layer (ω j) := H.enters j _
    let r := shift F w α v (F.antitone hw hv)
    have hr : ∀ β, coefficients r.log β ∈ F.layer (ω j) :=
      F.monomial_mem_polynomialLayer _ α hv
    refine ⟨p*r,H.same_shift p j z α _,?_,?_⟩
    · rw [H.coord_mul p r hr le_rfl α]
      simpa [coord,r,v] using hz
    · intro β i hi h
      rw [H.coord_mul p r hr hi β]
      suffices hzero : coord b r β i = 0 by rw [hzero,add_zero]
      by_cases hβ : β = α
      · have hij := h.resolve_right (not_not.mpr hβ)
        simp [coord,r,v,hβ,hij]
      · simp [coord,r,hβ]
  · refine ⟨p,Same.refl Γ p,?_,fun _ _ _ _ => rfl⟩
    have h := (F.adapted_iff_coefficients w p.log).mp p.adapted α
    rw [coord,H.zero _ _ (lt_of_not_ge hw) _ h,abs_zero]
    exact H.pos.le

end Grid
end ArrayChowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Integral
/-! # A common integral step along every adapted basis direction

When replacing the given rational basis by an adapted one, clear the finitely
many rational change-of-basis entries with one positive integer. Only the
inner grid of the input lattice is needed.
-/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct
namespace ArrayChowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s d l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

def gridStep (b : Basis (Fin d) ℚ L) (l : ℕ) : ℕ :=
  l * arrayDenominator (fun ji : Fin d × ι => e.repr (b ji.1) ji.2)

theorem axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ), (⟨((n:ℚ) * (B:ℚ)) • b j⟩ : F.Group) ∈ Γ := by
  classical
  let q : Fin d × ι → ℚ := fun ji => e.repr (b ji.1) ji.2
  refine ⟨Nat.mul_pos hl (arrayDenominator_pos q),?_⟩
  intro j n
  apply (bchSubgroupCoordinates_repr e Γ _).mp
  apply hin
  refine ⟨fun i => n * clearedArray q (j,i),?_⟩
  funext i
  change e.equivFun (((n:ℚ) * ((l * arrayDenominator q : ℕ):ℚ)) • b j) i = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply,
    Int.cast_mul, clearedArray_cast, Nat.cast_mul]
  change _ = l * ((n:ℚ) * ((arrayDenominator q:ℚ) * e.repr (b j) i))
  ring

theorem real_axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B : ℝ := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ),
      (⟨((n:ℝ) * B) • (b.baseChange ℝ) j⟩ : F.realification.Group) ∈
        Γ.map NilpotentLieBCHGroup.realificationHom := by
  let B := gridStep e b l
  obtain ⟨hB,h⟩ := axes F e Γ hl hin b
  refine ⟨Nat.cast_pos.mpr hB, ?_⟩
  intro j n
  refine ⟨_, h j n, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change rationalLieInclusion (((n:ℚ) * (B:ℚ)) • b j) = ((n:ℝ) * (B:ℝ)) • (b.baseChange ℝ) j
  rw [map_smul, ← algebraMap_smul ℝ ((n:ℚ) * (B:ℚ))]
  simp only [map_mul, map_intCast, map_natCast, rationalLieInclusion_apply,
    Basis.baseChange_apply]

omit [Fintype ι] in
theorem real_layer (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) (k : ℕ) :
    (F.realLayer k).toSubmodule = Submodule.span ℝ ((b.baseChange ℝ) '' {j | k ≤ ω j}) := by
  change (F.layer k).baseChange ℝ = _
  rw [h, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext j
  exact (Basis.baseChange_apply ℝ b j).symm

theorem grid_for_basis (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ) (hsort : Monotone ω)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) :
    Grid F.realification (b.baseChange ℝ) (Γ.map NilpotentLieBCHGroup.realificationHom)
      ω (gridStep e b l) := by
  obtain ⟨hB,hstep⟩ := real_axes F e Γ hl hin b
  refine ⟨hB,hsort,?_,?_,hstep⟩
  · intro j t
    change t • (b.baseChange ℝ) j ∈ (F.realLayer (ω j)).toSubmodule
    rw [real_layer F b ω h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,by simp,rfl⟩)
  · intro k j hj v hv
    change v ∈ (F.realLayer k).toSubmodule at hv
    rw [real_layer F b ω h, (b.baseChange ℝ).mem_span_image] at hv
    by_contra hne
    exact (not_le_of_gt hj) (hv (Finsupp.mem_support_iff.mpr hne))

theorem exists_grid (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ) (B : ℝ),
      Grid F.realification (b.baseChange ℝ)
        (Γ.map NilpotentLieBCHGroup.realificationHom) ω B := by
  let : FiniteDimensional ℚ L := Module.Finite.of_basis e
  obtain ⟨b,ω,hsort,_,h⟩ := F.exists_sorted_adapted_basis
  exact ⟨b,ω,_,grid_for_basis F e Γ hl hin b ω hsort h⟩

end ArrayChowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Reduce
/-! # Simultaneous reduction of all polynomial coefficients

At each basis index we correct the finite support of the current logarithm.
The support can change after a correction. The triangular identities show
that earlier basis indices stay fixed and that no new monomials appear at
the current index.
-/

noncomputable section
noncomputable section
open Module Finset OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace ArrayChowla.OrbitReduction.Grid

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

theorem adjust (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (S : Finset (σ →₀ ℕ)) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α ∈ S, |coord b q α j| ≤ B) ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ∉ S) → coord b q β i = coord b p β i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p,Same.refl Γ p,by simp,fun _ _ _ _ => rfl⟩
  | @insert α S hα ih =>
    obtain ⟨p',hp',ha,hb⟩ := ih
    obtain ⟨q,hq,hqα,hq'⟩ := H.move p' j α
    refine ⟨q,hq.trans hp',?_,?_⟩
    · intro β hβ
      rcases mem_insert.mp hβ with h | h
      · exact h.symm ▸ hqα
      · rw [hq' _ _ le_rfl (.inr (fun he => hα (he ▸ h)))]
        exact ha β h
    · intro β i hi h
      rw [hq' _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inl he))))]
      exact hb _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inr he))))

theorem adjust_row (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) (j : Fin d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α, |coord b q α j| ≤ B) ∧
      ∀ β i, i < j → coord b q β i = coord b p β i := by
  classical
  obtain ⟨q,hq,hb,hu⟩ := H.adjust p j (coefficients p.log).support
  refine ⟨q,hq,?_,fun β i hi => hu _ _ hi.le (.inl hi.ne)⟩
  intro α
  by_cases ha : α ∈ (coefficients p.log).support
  · exact hb _ ha
  · rw [hu _ _ le_rfl (.inr ha),coord,Finsupp.notMem_support_iff.mp ha]
    simpa only [map_zero,Finsupp.zero_apply,abs_zero] using H.pos.le

theorem adjust_first (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (n : ℕ) (hn : n ≤ d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧
      ∀ α (j : Fin d), j.val < n → |coord b q α j| ≤ B := by
  induction n with
  | zero => exact ⟨p,Same.refl Γ p,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨p',hp',h⟩ := ih (Nat.le_of_succ_le hn)
    let j : Fin d := ⟨n,hn⟩
    obtain ⟨q,hq,hj,he⟩ := H.adjust_row p' j
    refine ⟨q,hq.trans hp',?_⟩
    intro α i hi
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)) with hlt | hr
    · rw [he _ _ (show i < j from hlt)]
      exact h α i hlt
    · rw [show i = j from Fin.ext hr]
      exact hj α

theorem reduce (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ ∀ α j, |coord b q α j| ≤ B := by
  obtain ⟨q,hq,h⟩ := H.adjust_first p d le_rfl
  exact ⟨q,hq,fun α j => h α j j.isLt⟩

end ArrayChowla.OrbitReduction.Grid
end
end

-- Chowla.OrbitReduction.Bounded
/-! # Uniform reduction for polynomial orbits in a rational filtered group

The bound depends only on the original rational model and its inner grid.
It is independent of the number of parameters and their weights.
-/

noncomputable section
noncomputable section
open Module Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
namespace ArrayChowla.OrbitReduction

theorem basis_transfer {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommGroup M]
    [Module ℝ M] (b : Basis κ ℝ M) (e : Basis ι ℝ M) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : M, (∀ j, |b.repr v j| ≤ B) → ∀ i, |e.repr v i| ≤ C := by
  classical
  let f : ι → ℝ := fun i => ∑ j, B * |e.repr (b j) i|
  have hp (i : ι) : 0 ≤ f i :=
    sum_nonneg (fun j _ => mul_nonneg hB.le (abs_nonneg _))
  have hsum := sum_nonneg (s := univ) (fun i _ => hp i)
  refine ⟨1 + ∑ i, f i, by linarith, ?_⟩
  intro v h i
  have hu : f i ≤ ∑ k, f k := single_le_sum (fun k _ => hp k) (mem_univ i)
  refine le_trans ?_ (show f i ≤ 1 + ∑ k, f k by linarith)
  change |e.coord i v| ≤ f i
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

/-- Right multiplication by integer-valued polynomial corrections produces
a representative with every logarithmic coefficient in a fixed box. -/
theorem exists_bounded_representative (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : Type*} (w : σ → ℕ) (p : F.realification.PolynomialOrbit w),
      ∃ q : F.realification.PolynomialOrbit w,
        Same (Γ.map NilpotentLieBCHGroup.realificationHom) q p ∧
          ∀ α i, |(e.baseChange ℝ).repr (coefficients q.log α) i| ≤ C := by
  obtain ⟨b,ω,B,h⟩ := exists_grid F e Γ hl hin
  obtain ⟨C,hC,hv⟩ := basis_transfer (b.baseChange ℝ) (e.baseChange ℝ) h.pos
  refine ⟨C,hC,?_⟩
  intro σ w p
  obtain ⟨q,hq,hq'⟩ := h.reduce p
  exact ⟨q,hq,fun α => hv _ (hq' α)⟩

end ArrayChowla.OrbitReduction
end
end

-- Chowla.Adapted.Basis
/-! # A controlled change of basis for a fixed nilmanifold

The adapted basis uses the same index type as the original basis. The
rational and real Lie groups, lattices and filtrations remain unchanged.
-/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace ArrayChowla.Adapted

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}

/-- The index `n` allows the basis to be constructed first in the intrinsic
dimension and then taken in the original index type without transporting
the original model. -/
structure Control (D : RationalFilteredNilmanifold L s d) (p : ℝ) (n : ℕ) where
  basis : Basis (Fin n) ℚ L
  weight : Fin n → ℕ
  sorted : Monotone weight
  central : IsCentralLieBasis basis
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (basis '' {i | j ≤ weight i})
  grid : ℕ
  grid_pos : 0 < grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis D.lattice
  outer : bchSubgroupCoordinates basis D.lattice ⊆ denominatorGrid grid
  grid_le : (grid:ℝ) ≤ exp ((p+3)^9)
  forward : ∀ i j, RationalHeightLE (D.basis.repr (basis i) j) ⌈exp p⌉₊
  backward : ∀ i j, RationalHeightLE (basis.repr (D.basis i) j)
    (rationalSolveHeight n ⌈exp p⌉₊)
  bracket : ∀ i j k, rationalLogHeight (lieStructureConstants basis i j k) ≤ (p+3)^11
  nonneg : 0 ≤ p
  original : D.GeometryComplexityLE p

theorem exists_control (D : RationalFilteredNilmanifold L s d)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    Nonempty (Control D p d) := by
  have hr : finrank ℚ L = d := by rw [finrank_eq_card_basis D.basis, Fintype.card_fin]
  suffices Nonempty (Control D p (finrank ℚ L)) by rwa [hr] at this
  have hd : (Fintype.card (Fin d):ℝ) ≤ p+1 := by
    rw [Fintype.card_fin]; linarith [hD.1]
  obtain ⟨b,w,N,hw,hc,hl,hb,hi,hs,hN,hN',hin,hout⟩ :=
    D.filtration.exists_adapted_basis_and_grid D.basis (fun i => D.layerBasis i)
      (fun i => (D.layerBasis i).span_eq) D.lattice (one_le_ceil_exp p) D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.2 i j k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid (by linarith : 0 ≤ p+1) hd (ceil_exp_le_exp_add_one hp)
      (hD.2.1.trans (exp_le_exp.mpr (by linarith)))
  have he : p+1+2 = p+3 := by ring
  rw [he] at hN' hs
  exact ⟨⟨b,w,hw,hc,hl,N,hN,hin,hout,hN',hb,hi,
    fun i j k => (rationalLogHeight_le_iff _ _).mpr (hs i j k),hp,hD⟩⟩

namespace Control

variable {D : RationalFilteredNilmanifold L s d} (A : Control D p d)

def model : RationalFilteredNilmanifold L s d :=
  D.filtration.ofAdaptedBasis A.basis A.weight A.layers D.lattice A.grid A.grid_pos A.inner A.outer

theorem model_layers (j : ℕ) :
    A.model.filtration.layer j = Submodule.span ℚ (A.model.basis '' {i | j ≤ A.weight i}) :=
  A.layers j

theorem geometry : A.model.GeometryComplexityLE ((p+3)^11) := by
  have hp := A.nonneg
  have hb : 1 ≤ p+3 := by linarith
  have h₁ : p+3 ≤ (p+3)^11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ 11 by decide)
  exact D.filtration.ofAdaptedBasis_geometry A.basis A.weight A.layers D.lattice
    A.grid A.grid_pos A.inner A.outer (by positivity) (by linarith [A.original.1])
    (A.grid_le.trans (exp_le_exp.mpr (pow_le_pow_right₀ hb (by decide)))) A.bracket

theorem forward_height (i j : Fin d) :
    rationalLogHeight (D.basis.repr (A.model.basis i) j) ≤ p+1 :=
  rationalLogHeight_le_of_height (A.forward i j) (ceil_exp_le_exp_add_one A.nonneg)

theorem inverse_bound (A : Control D p d) :
    (rationalSolveHeight d ⌈exp p⌉₊:ℝ) ≤ exp ((p+3)^5) := by
  rw [show p+3 = p+1+2 by ring]
  exact rationalSolveHeight_le_budget d ⌈exp p⌉₊ (by linarith [A.nonneg])
    (by linarith [A.original.1]) (ceil_exp_le_exp_add_one A.nonneg)

theorem backward_height (i j : Fin d) :
    rationalLogHeight (A.model.basis.repr (D.basis i) j) ≤ (p+3)^5 :=
  rationalLogHeight_le_of_height (A.backward i j) A.inverse_bound

end Control
end ArrayChowla.Adapted
end

-- Chowla.Adapted.Metric
/-! # Two-sided metric comparison on the same quotient -/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace ArrayChowla.Adapted

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem comparison_cost (hp : 0 ≤ p) : ((p+3)^5 + 2)^2 ≤ (p+3)^11 := by
  have h : 1 ≤ p+3 := by linarith
  have h₁ : p+3 ≤ (p+3)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ 5 by decide)
  calc
    _ ≤ 3 * ((p+3)^5)^2 := by nlinarith [show 3 ≤ (p+3)^5 by linarith]
    _ ≤ (p+3) * ((p+3)^5)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

namespace Control

variable (A : Control D p d)

/-- A coordinate change controls both quotient distances. The arguments
are the very same cosets in both metrics. -/
theorem compare_dist (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist A.model.Space A.model.metricSpace.toDist x y ∧
    @dist A.model.Space A.model.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist D.Space D.metricSpace.toDist x y := by
  have hp := A.nonneg
  let B : ℝ≥0 := ⟨exp ((p+3)^5), (exp_pos _).le⟩
  have hb : p+1 ≤ (p+3)^5 := by
    have h : p+3 ≤ (p+3)^5 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith : 1 ≤ p+3) (show 1 ≤ 5 by decide)
    linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ (p+3)^5 := by
    rw [Fintype.card_fin]
    linarith [A.original.1]
  have h₁ (i j : Fin d) :
      |(D.basis.baseChange ℝ).repr ((A.basis.baseChange ℝ) j) i| ≤ B := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_one]
    exact (A.forward j i).abs_real_le.trans
      ((ceil_exp_le_exp_add_one hp).trans (exp_le_exp.mpr hb))
  have h₂ (j i : Fin d) :
      |(A.basis.baseChange ℝ).repr ((D.basis.baseChange ℝ) i) j| ≤ B := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_one]
    exact (A.backward i j).abs_real_le.trans A.inverse_bound
  have h := NilpotentLieBCHGroup.basisQuotientDist_exp_compare
    (A.basis.baseChange ℝ) (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 B (by positivity : 0 ≤ (p+3)^5)
    hd hd le_rfl h₁ h₂ x y
  have he := exp_le_exp.mpr (comparison_cost hp)
  constructor
  · let := A.model.metricSpace
    exact h.1.trans (mul_le_mul_of_nonneg_right he (@dist_nonneg A.model.Space _ x y))
  let := D.metricSpace
  exact h.2.trans (mul_le_mul_of_nonneg_right he (@dist_nonneg D.Space _ x y))

theorem original_dist_le (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist A.model.Space A.model.metricSpace.toDist x y :=
  (A.compare_dist x y).1

theorem adapted_dist_le (x y : D.Space) :
    @dist A.model.Space A.model.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist D.Space D.metricSpace.toDist x y :=
  (A.compare_dist x y).2

end Control
end ArrayChowla.Adapted
end

-- Chowla.Adapted.Niltest
/-! # Transport of niltests and their pointwise identities -/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace ArrayChowla.Adapted

theorem enlarged_budget {p : ℝ} (hp : 0 ≤ p) :
    p + (p+3)^11 ≤ (p+12)^12 := by
  have h1 : 1 ≤ p+3 := by linarith
  have h2 : p+3 ≤ (p+3)^11 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 11 by decide)
  calc
    _ ≤ (p+3)^11 * 2 := by linarith
    _ ≤ (p+12)^11 * (p+12) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
        (by norm_num) (by positivity)
    _ = _ := by rw [← pow_succ]

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

namespace Control

variable (A : Control D p d) {w : σ → ℕ}

def factor (p : ℝ) : ℝ≥0 := ⟨exp ((p+3)^11), (exp_pos _).le⟩

/-- The orbit and the function on cosets are definitionally identical.
Only the metric changes. -/
def rebase (T : D.Niltest w) : A.model.Niltest w where
  orbit := T.orbit
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound * factor p
  norm_le := T.norm_le
  lipschitz := by
    let := A.model.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have ht : dist (T.observable x) (T.observable y) ≤
        (T.lipBound:ℝ) * @dist D.Space D.metricSpace.toDist x y := by
      let := D.metricSpace
      exact T.lipschitz.dist_le_mul x y
    rw [NNReal.coe_mul, mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (A.original_dist_le x y) T.lipBound.coe_nonneg)

theorem rebase_eval (T : D.Niltest w) (z : σ → ℤ) :
    (A.rebase T).eval z = T.eval z := rfl

theorem rebase_norm (T : D.Niltest w) :
    (A.rebase T).normBound = T.normBound := rfl

theorem rebase_complexity {T : D.Niltest w} (h : T.ComplexityLE p) :
    (A.rebase T).ComplexityLE ((p+12)^12) := by
  have hp := A.nonneg
  have he := enlarged_budget hp
  have hh : 1 ≤ exp ((p+3)^11) := Real.one_le_exp (by positivity)
  refine ⟨A.geometry.mono _ ((le_add_of_nonneg_left hp).trans he), ?_⟩
  change Real.log (2+(T.normBound:ℝ)+(T.lipBound:ℝ)*exp ((p+3)^11)) ≤ _
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ (2+(T.normBound:ℝ)+(T.lipBound:ℝ)) * exp ((p+3)^11) := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (by positivity) hh) _
    _ ≤ exp p * exp ((p+3)^11) :=
      mul_le_mul_of_nonneg_right (RationalFilteredNilmanifold.Niltest.observable_budget h)
        (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr he

end Control
end ArrayChowla.Adapted
end

-- Chowla.LocalLift.Growth
/-! # Composing bounds on the logarithmic scale -/

noncomputable section
noncomputable section

open OAI.Erdos3 Polynomial
namespace ArrayChowla.LocalLift

def Cost (f : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ u : ℝ, f u = P.eval₂ (Nat.castRingHom ℝ) u

namespace Cost
variable {f g : ℝ → ℝ}

theorem var : Cost (fun u => u) :=
  ⟨X,fun _ => by simp⟩
theorem nat (a : ℕ) : Cost (fun _ => (a:ℝ)) :=
  ⟨C a,fun _ => by simp⟩
theorem one : Cost (fun _ => (1:ℝ)) := by simpa using nat 1
theorem two : Cost (fun _ => (2:ℝ)) := by simpa using nat 2
theorem three : Cost (fun _ => (3:ℝ)) := by simpa using nat 3
theorem four : Cost (fun _ => (4:ℝ)) := by simpa using nat 4
theorem fortyThree : Cost (fun _ => (43:ℝ)) := by simpa using nat 43

theorem add (hf : Cost f) (hg : Cost g) : Cost (fun u => f u + g u) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P+Q,fun u => by simp only [hP,hQ,eval₂_add]⟩

theorem mul (hf : Cost f) (hg : Cost g) : Cost (fun u => f u * g u) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P*Q,fun u => by simp only [hP,hQ,eval₂_mul]⟩

theorem pow (hf : Cost f) (a : ℕ) : Cost (fun u => (f u)^a) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P^a,fun u => by simp only [hP,eval₂_pow]⟩

theorem bound (hf : Cost f) : ∃ C : ℕ, 2 ≤ C ∧ ∀ u, 0 ≤ u → f u ≤ (u+C)^C := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨C,hC,hc⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C,hC,fun u hu => ?_⟩
  rw [hP]
  exact hc u hu

end Cost
end ArrayChowla.LocalLift
end
end

-- Chowla.Mellin.Double
/-! # A weighted fourth-moment bound with arbitrary phases

The prime weights disappear upon applying Cauchy–Schwarz in the two
prime indices. Squaring the resulting Gram entries makes a sharp-cutoff
estimate with a single inverse power of frequency summable.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace ArrayChowla.Mellin

variable {α β : Type*} (I : Finset α) (T : Finset β)
  (w : α → ℝ) (e : α → β → ℂ) (f : β → ℂ)

/-- The matrix on the prime indices before Cauchy–Schwarz. -/
def dataKernel (p q : β) : ℂ :=
  ∑ i ∈ I, (w i : ℂ) * e i p * conj (e i q)

/-- The matrix on the frequencies after Cauchy–Schwarz. -/
def waveKernel (i j : α) : ℂ :=
  ∑ p ∈ T, e i p * conj (e j p)

theorem energy_expansion :
    ((∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2 : ℝ) : ℂ) =
      ∑ v ∈ T ×ˢ T, f v.1 * conj (f v.2) * dataKernel I w e v.1 v.2 := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',map_sum,map_mul,sum_mul_sum,dataKernel]
  simp only [mul_sum]
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem kernel_identity :
    (∑ v ∈ T ×ˢ T, ‖dataKernel I w e v.1 v.2‖^2) =
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * ‖waveKernel T e i j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',dataKernel,waveKernel,map_sum,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- A finite Hilbert–Schmidt inequality. There is no separation or
spacing condition on the family of row vectors. -/
theorem weighted_gram (hf : ∀ p ∈ T, ‖f p‖ ≤ 1) :
    (∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2)^2 ≤
      (T.card:ℝ)^2 * ∑ i ∈ I, ∑ j ∈ I, w i * w j * ‖waveKernel T e i j‖^2 := by
  let G (v : β × β) := dataKernel I w e v.1 v.2
  have h : |∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2| ≤ ∑ v ∈ T ×ˢ T, ‖G v‖ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,energy_expansion]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hf _ h₁)).trans (hf _ h₂))
  rw [← kernel_identity,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  simpa [G,sq (T.card:ℝ)] using
    sum_mul_sq_le_sq_mul_sq (T ×ˢ T) (fun _ => (1:ℝ)) (fun v => ‖G v‖)

theorem scaled_gram (hf : ∀ p ∈ T, ‖f p‖ ≤ 1) (b : α → ℝ) (r : ℝ) :
    (∑ i ∈ I, (r * ‖∑ p ∈ T, f p * e i p‖ * b i)^2)^2 ≤
      (r * T.card)^2 * ∑ i ∈ I, (b i)^2 *
        ∑ j ∈ I, (b j)^2 * (r * ‖waveKernel T e i j‖)^2 := by
  have h := mul_le_mul_of_nonneg_left (weighted_gram I T (fun i => (b i)^2) e f hf)
    (sq_nonneg (r^2))
  simp only [mul_sum] at h
  convert h using 1
  · rw [← mul_pow]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end ArrayChowla.Mellin
end

-- Chowla.Pair.Slice
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Pair

open scoped BigOperators

/-- A nonempty residue class in an interval, indexed from its first point. -/
theorem slice {S : Finset ℕ} {m r : ℕ} (hm : 0 < m)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    (hs : (S.filter fun t => t % m = r).Nonempty) :
    ∃ B n : ℕ, B ∈ S ∧ 0 < n ∧ B + m*(n-1) ∈ S ∧
      S.filter (fun t => t % m = r) = (range n).image (fun i => B+m*i) := by
  let T := S.filter fun t => t % m = r
  let B := T.min' hs
  let C := T.max' hs
  have hb : B ∈ T := T.min'_mem hs
  have hc : C ∈ T := T.max'_mem hs
  have hB := mem_filter.mp hb
  have hC := mem_filter.mp hc
  have hbc : B ≤ C := T.min'_le _ hc
  have hmem (i : ℕ) (hi : i ≤ (C-B)/m) : B+m*i ∈ T := by
    have hu := (Nat.le_div_iff_mul_le hm).mp hi
    rw [mul_comm] at hu
    refine mem_filter.mpr ⟨hS B hB.1 C hC.1 _ (by omega) (by omega),?_⟩
    simpa [Nat.add_mul_mod_self_left] using hB.2
  refine ⟨B,(C-B)/m + 1,hB.1,Nat.succ_pos _,?_,?_⟩
  · simpa only [Nat.add_sub_cancel] using (mem_filter.mp (hmem ((C-B)/m) le_rfl)).1
  ext t
  constructor
  · intro ht
    have hl : B ≤ t := T.min'_le _ ht
    have hu : t ≤ C := T.le_max' _ ht
    have hd : m ∣ t-B := (Nat.modEq_iff_dvd' hl).mp
      (hB.2.trans (mem_filter.mp ht).2.symm)
    refine mem_image.mpr ⟨(t-B)/m,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right hu _))),?_⟩
    rw [Nat.mul_div_cancel' hd]
    omega
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hmem i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- Removing a bounded periodic factor costs only the period; no interval
endpoints are rounded, and the center is in the original interval. -/
theorem strip {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    {ψ F : ℕ → ℂ} (hψ : Function.Periodic ψ m) (hψ' : ∀ i, ‖ψ i‖ ≤ 1)
    {v : ℝ} (hv : 0 < v) (hh : v ≤ ‖∑ i ∈ S, ψ i * F i‖) :
    ∃ B n : ℕ, B ∈ S ∧ 0 < n ∧ B + m*(n-1) ∈ S ∧
      v ≤ m * ‖∑ i ∈ range n, F (B+m*i)‖ := by
  let t (r : ℕ) := ∑ i ∈ S with i % m = r, ψ i * F i
  have eq : ∑ r ∈ range m, t r = ∑ i ∈ S, ψ i * F i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.mod_lt i hm)) _
  obtain ⟨r,_,hr⟩ := exists_max_image (range m) (fun j => ‖t j‖)
    ⟨0,mem_range.mpr hm⟩
  have hvt : v ≤ m * ‖t r‖ := calc
    _ ≤ ‖∑ r ∈ range m, t r‖ := eq.symm ▸ hh
    _ ≤ ∑ j ∈ range m, ‖t j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range m, ‖t r‖ := sum_le_sum hr
    _ = _ := by simp
  have hs : (S.filter fun i => i % m = r).Nonempty := by
    by_contra! h
    simp [t,h] at hvt
    exact hv.not_ge hvt
  obtain ⟨B,n,hB,hn,hC,hT⟩ := slice hm hS hs
  refine ⟨B,n,hB,hn,hC,hvt.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have h₁ : t r = ψ B * ∑ i ∈ range n, F (B+m*i) := by
    unfold t
    rw [hT,sum_image, mul_sum]
    · apply sum_congr rfl
      intro i _
      have h := hψ.nat_mul i B
      rw [Nat.cast_id,mul_comm i m] at h
      rw [h]
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)
  rw [h₁,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hψ' B)

end ArrayChowla.Pair
end
end

-- Chowla.Pair.Adapted
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module

/-- In the product geometry each basis vector carries the weight of the
corresponding basis vector of its own factor. No basis change is needed. -/
theorem adapted {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (w : ∀ i, Fin (d i) → ℕ)
    (hw : ∀ i j, (D i).filtration.layer j =
      Submodule.span ℚ ((D i).basis '' {k | j ≤ w i k})) :
    ∃ W : Fin (Fintype.card (Σ i, Fin (d i))) → ℕ, ∀ j, (pi D).filtration.layer j =
      Submodule.span ℚ ((pi D).basis '' {k | j ≤ W k}) := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let W := fun k => w (e.symm k).1 (e.symm k).2
  refine ⟨W, fun j => ?_⟩
  ext x
  rw [Basis.mem_span_image]
  change x ∈ (NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer j ↔ _
  rw [NilpotentLieFiltration.mem_pi_layer]
  have re (k) : (pi D).basis.repr x k =
      (D (e.symm k).1).basis.repr (x (e.symm k).1) (e.symm k).2 := by
    change (productFinBasis D).repr x k = _
    rw [productFinBasis,Basis.repr_reindex_apply,Pi.basis_repr]
  constructor
  · intro h k hk
    have hx := h (e.symm k).1
    rw [hw,Basis.mem_span_image] at hx
    apply hx
    exact Finsupp.mem_support_iff.mpr ((re k) ▸ Finsupp.mem_support_iff.mp hk)
  · intro h i
    rw [hw,Basis.mem_span_image]
    intro k hk
    have ht : (pi D).basis.repr x (e ⟨i,k⟩) ≠ 0 := by
      rw [re,e.symm_apply_apply]
      exact Finsupp.mem_support_iff.mp hk
    have ha : j ≤ W (e ⟨i,k⟩) := h (Finsupp.mem_support_iff.mpr ht)
    unfold W at ha
    rw [e.symm_apply_apply] at ha
    exact ha

end ArrayChowla.Pair
end
end

-- Chowla.Terminal.Center
/-! # A bounded basis of the center and a line in the kernel of a frequency -/

noncomputable section

open OAI.Erdos3 Module Real Finset
open scoped BigOperators Classical
noncomputable section
namespace ArrayChowla.Terminal.Center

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
end ArrayChowla.Terminal.Center
end
end

-- Chowla.Terminal.Line
/-! # A bounded integral line in the kernel of a frequency -/

noncomputable section

open OAI.Erdos3 Module Real Finset
open scoped BigOperators Classical
noncomputable section
namespace ArrayChowla.Terminal.Center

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

end ArrayChowla.Terminal.Center
end
end
