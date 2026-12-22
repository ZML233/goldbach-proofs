import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A035Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A049PrimeTwist

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.PrimeTwist.ChartGraph
/-!
# Splitting labelled graphs by their high coefficients

An edge touching any high coefficient can be counted in one layer.
The remaining induced graph admits charts of lower degree.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] {J d : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {K F R Y Q : ℝ}

/-- Edges with at least one endpoint failing a vertex predicate. -/
def touching (E : Edges ι) (f : ι → Prop) (i j : ι) : Finset (ℕ × ℕ) :=
  if f i ∧ f j then ∅ else E i j

theorem mem_touching {f : ι → Prop} {i j : ι} {p q : ℕ} :
    (p,q) ∈ touching E f i j ↔ (p,q) ∈ E i j ∧ ¬ (f i ∧ f j) := by
  unfold touching
  split <;> simp_all

theorem touching_positions (hp : Positions E X (dyadicPrimes Q) Y Q) (f : ι → Prop) :
    Positions (touching E f) X (dyadicPrimes Q) Y Q :=
  { hp with
    labels := fun {_ _ _ _} he => hp.labels (mem_touching.mp he).1
    loc := fun {_ _ _ _} he => hp.loc (mem_touching.mp he).1 }

/-- Number of labelled edges including all prime multiplicities. -/
def edgeMass (Q : ℝ) (E : Edges ι) (V : Finset ι) : ℝ :=
  ((∑ i ∈ V, ∑ j ∈ V, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2

theorem edgeMass_split (Q : ℝ) (E : Edges ι) (V : Finset ι) (f : ι → Prop) :
    edgeMass Q E V = edgeMass Q (touching E f) V + edgeMass Q E (V.filter f) := by
  have h : ∑ i ∈ V, ∑ j ∈ V, (E i j).card =
      (∑ i ∈ V, ∑ j ∈ V, (touching E f i j).card) +
        ∑ i ∈ V.filter f, ∑ j ∈ V.filter f, (E i j).card := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : f i
    · rw [ite_eq_left hi, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : f j <;> simp [touching, hi, hj]
    · simp [touching, hi]
  rw [edgeMass, edgeMass, edgeMass, h, Nat.cast_add, add_div]

structure ChartGraph (d : ℕ) (W L : α → ℝ) (K F Y : ℝ) (X : ι → ℝ)
    (P : ι → Polynomial ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  degree : ∀ i ∈ V, (P i).natDegree ≤ d
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
    ChartEdge d W L K F (delta Y X i j p q) (P i) (P j)

def lowVertex (d : ℕ) (R F : ℝ) (P : ι → Polynomial ℝ) (i : ι) : Prop :=
  |upperCoeff d (P i)| ≤ chartCutoff d R F

theorem ChartGraph.lower (h : ChartGraph d W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hd : 1 ≤ d) (R : ℝ) :
    ChartGraph (d-1) W L K (nextError d R F) Y X (fun i => withoutTop d (P i))
      E (V.filter (lowVertex d R F P)) := by
  refine ⟨fun i hi => degree_withoutTop (h.degree i (mem_filter.mp hi).1), ?_⟩
  intro i hi j hj p q he
  obtain ⟨hi', hxi⟩ := mem_filter.mp hi
  obtain ⟨hj', hxj⟩ := mem_filter.mp hj
  exact (h.edge i hi' j hj' he).lower hd ((delta_small hp he).trans (by norm_num)) hxi hxj

theorem ChartGraph.high (h : ChartGraph d W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hd : 2 ≤ d) (hF : 0 < F) :
    edgeMass Q (touching E (lowVertex d R F P)) V ≤ 6 * stripCost Q J * (V.card : ℝ) := by
  have hR := hs.R_nonneg
  have hD := mul_pos (coefficientLoss_pos d) hF
  refine hs.layer_sum (U := fun i => lowerCoeff d (P i)) (A := fun i => upperCoeff d (P i))
    (L := rowAt d L) (touching_positions hp _) hD ?_
  intro i hi j hj p q he
  obtain ⟨hpq, hhigh⟩ := mem_touching.mp he
  have he' := h.edge _ hi _ hj hpq
  have hi' := h.degree i hi
  have hj' := h.degree j hj
  refine he'.layer hd hi' hj' hF (Or.inl ?_)
  have ht := he'.upper hd hi' hj' hF
  by_contra! hh
  apply hhigh
  have hc : 128 * (R + 1) * (coefficientLoss d * F) + coefficientLoss d * F ≤ chartCutoff d R F := by
    unfold chartCutoff
    nlinarith [mul_nonneg hR hD.le]
  have hm : |upperCoeff d (P j)| ≤
      |upperCoeff d (P i)| + |upperCoeff d (P i) - upperCoeff d (P j)| := by
    simpa using abs_sub (upperCoeff d (P i)) (upperCoeff d (P i) - upperCoeff d (P j))
  exact ⟨by unfold lowVertex; linarith, by unfold lowVertex; linarith⟩

theorem ChartGraph.base (h : ChartGraph 2 W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F) (hl : ∃ t, chartCutoff 2 R F ≤ |L t|) :
    edgeMass Q E V ≤ 6 * stripCost Q J * (V.card : ℝ) := by
  have hD := mul_pos (coefficientLoss_pos 2) hF
  refine hs.layer_sum (U := fun i => lowerCoeff 2 (P i)) (A := fun i => upperCoeff 2 (P i))
    (L := rowAt 2 L) hp hD ?_
  intro i hi j hj p q he
  obtain ⟨t, ht⟩ := hl
  refine (h.edge i hi j hj he).layer le_rfl (h.degree i hi) (h.degree j hj) hF
    (Or.inr ⟨t, ?_⟩)
  simp only [rowAt, ite_true]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (128 : ℝ) ≤ 130)
      (by linarith [hs.R_nonneg])) hD.le).trans ht

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartBound
/-!
# A polynomial bound on the central drift

The proof descends in the degree. Each step discards only edges
touching large coefficients. The explicit loss in the drift threshold
is polynomial in the strip height and linear in the original error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] {J n : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {K F R Y Q : ℝ}

/-- Constants depending only on the excess degree over two. -/
def chartConstant : ℕ → ℝ
  | 0 => 130 * coefficientLoss 2
  | n + 1 => chartConstant n *
      (1 + 260 * coefficientLoss (n+3) * ((n+3 : ℕ) : ℝ) ^ (n+3))

theorem chartConstant_pos (n : ℕ) : 0 < chartConstant n := by
  induction n with
  | zero => exact mul_pos (by norm_num) (coefficientLoss_pos _)
  | succ n ih =>
    rw [chartConstant]
    have := coefficientLoss_pos (n+3)
    positivity

def chartMargin (n : ℕ) (R F : ℝ) : ℝ :=
  chartConstant n * (R + 1) ^ (n+1) * F

theorem margin_step (n : ℕ) (hR : 0 ≤ R) (hF : 0 < F) :
    chartMargin n R (nextError (n+3) R F) ≤ chartMargin (n+1) R F := by
  have hc := chartConstant_pos n
  have hh : nextError (n+3) R F ≤
      (1 + 260 * coefficientLoss (n+3) * ((n+3 : ℕ) : ℝ) ^ (n+3)) * (R+1) * F := by
    unfold nextError chartCutoff
    linear_combination mul_nonneg hR hF.le
  rw [chartMargin, chartMargin, chartConstant]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq ?_)
  ring

theorem ChartGraph.bound (h : ChartGraph (n+2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F) (hl : ∃ t, chartMargin n R F ≤ |L t|) :
    edgeMass Q E V ≤ ((n : ℝ) + 1) * (6 * stripCost Q J) * (V.card : ℝ) := by
  induction n generalizing F V P with
  | zero =>
    obtain ⟨t, ht⟩ := hl
    have hh : chartMargin 0 R F = chartCutoff 2 R F := by
      rw [chartMargin, chartConstant, chartCutoff]; ring
    rw [hh] at ht
    simpa only [Nat.cast_zero, zero_add, one_mul] using h.base hp hs hF ⟨t, ht⟩
  | succ n ih =>
    let f := lowVertex (n+3) R F P
    obtain ⟨t, ht⟩ := hl
    have hhi := h.high hp hs (by omega) hF
    have hlow := ih (h.lower hp (by omega) R) (nextError_pos hs.R_nonneg hF (n+3))
      ⟨t, (margin_step n hs.R_nonneg hF).trans ht⟩
    rw [edgeMass_split Q E V f]
    refine (add_le_add hhi hlow).trans ?_
    have hV : ((V.filter f).card : ℝ) ≤ V.card := Nat.cast_le.mpr (card_filter_le _ _)
    have hc := stripCost_nonneg Q J
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (by positivity))).trans
      (le_of_eq ?_)
    push_cast
    ring

/-- A large drift on a graph with a polynomial correction forces a
small horizontal integer linear form as soon as the edge count exceeds
the strip bound. -/
theorem ChartGraph.small_drift (h : ChartGraph (n+2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F)
    (hd : ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    ∀ t, |L t| < chartMargin n R F := by
  intro t
  by_contra! hlarge
  have hh := h.bound hp hs hF ⟨t, hlarge⟩
  have hc := stripCost_nonneg Q J
  apply hd.not_ge
  exact (hh.trans (mul_le_mul_of_nonneg_left (hp.card_bound V) (by positivity))).trans
    (le_of_eq (by ring))

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartObstruction
/-!
# A finite horizontal obstruction from polynomial charts

The other is explicit. Either one of the tested horizontal
integer forms is already small, or the upper bound for the central
drift makes a nonzero column of that drift small.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J n : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {D K F R Y Q : ℝ}

/-- One nonzero integer column suffices. -/
def HasColumn (W L : α → ℝ) (D : ℝ) : Prop :=
  ∃ (t : α) (m : α → ℤ), m ≠ 0 ∧ (∀ i, |(m i : ℝ)| ≤ D) ∧
    L t = ∑ i, (m i : ℝ) * W i

def HorizontalObstruction (W : α → ℝ) (D A : ℝ) : Prop :=
  ∃ m : α → ℤ, m ≠ 0 ∧ (∀ i, |(m i : ℝ)| ≤ D) ∧ |∑ i, (m i : ℝ) * W i| < A

theorem ChartGraph.obstruction (h : ChartGraph (n+2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hF : 0 < F) (hc : HasColumn W L D)
    (hd : ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max D (2 * R + 2)) (max (chartMargin n R F) (2 * R + 1)) := by
  by_cases hg : HorizontalGap W R
  · obtain ⟨t, m, hm, hb, he⟩ := hc
    refine ⟨m, hm, fun i => (hb i).trans (le_max_left _ _), ?_⟩
    rw [← he]
    exact (h.small_drift hp (hs hg) hF hd t).trans_le (le_max_left _ _)
  · unfold HorizontalGap at hg
    push Not at hg
    obtain ⟨m, hm, hb, he⟩ := hg
    exact ⟨m, hm, fun i => (hb i).trans (le_max_right _ _), he.trans_le (le_max_right _ _)⟩

/-- Polynomial-chart form of the horizontal obstruction, uniformly over
all choices of the graph, lifts, charts and integer row. -/
theorem eventually_chart_obstruction (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α ι : Type*} [Fintype α] (W L : α → ℝ) (J n : ℕ) (D F : ℝ)
      (E : Edges ι) (V : Finset ι) (X : ι → ℝ) (P : ι → Polynomial ℝ),
      (Fintype.card α : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      (∀ t, |W t| ≤ Y ^ C) → 0 < F → HasColumn W L D →
      Positions E X (dyadicPrimes Q) Y Q → ChartGraph (n+2) W L K F Y X P E V →
      ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V →
      HorizontalObstruction W (max D (2 * R + 2)) (max (chartMargin n R F) (2 * R + 1)) := by
  filter_upwards [eventually_stripBudget hGRH C hC] with Y hs
  intro Q K R hQ₁ hQ₂ hK hRY α ι _ W L J n D F E V X P hα hJ hR hW hF hc hp h hd
  exact h.obstruction hp (fun hg => hs Q K R hQ₁ hQ₂ hK hRY W J hα hJ hR hg hW) hF hc hd

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Bracket
/-!
# Integral alternating central forms

For a nonzero form the induced horizontal row contains a nonzero
integer column. Its size and the bilinear errors are explicit.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {D K : ℝ}

/-- Integral alternating matrix of a scalar central coordinate. -/
structure Bracket (α : Type*) where
  M : α → α → ℤ
  skew : ∀ i j, M i j = - M j i
  nonzero : ∃ i j, M i j ≠ 0

namespace Bracket

def apply (B : Bracket α) (x y : α → ℝ) : ℝ :=
  ∑ j, (∑ i, (B.M i j : ℝ) * x i) * y j

def row (B : Bracket α) (x : α → ℝ) (j : α) : ℝ :=
  2 * ∑ i, (B.M i j : ℝ) * x i

def Bounded (B : Bracket α) (D : ℝ) : Prop :=
  ∀ i j, |(B.M i j : ℝ)| ≤ D

variable (B : Bracket α)

theorem add_left (x y z : α → ℝ) :
    B.apply (x + y) z = B.apply x z + B.apply y z := by
  simp only [apply, Pi.add_apply, mul_add, sum_add_distrib, add_mul]

theorem add_right (x y z : α → ℝ) :
    B.apply x (y + z) = B.apply x y + B.apply x z := by
  simp only [apply, Pi.add_apply, mul_add, sum_add_distrib]

theorem smul_left (a : ℝ) (x y : α → ℝ) : B.apply (a • x) y = a * B.apply x y := by
  simp only [apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

theorem smul_right (a : ℝ) (x y : α → ℝ) : B.apply x (a • y) = a * B.apply x y := by
  simp only [apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem flip (x y : α → ℝ) : B.apply x y = - B.apply y x := by
  simp only [apply, sum_mul, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [B.skew i j, Int.cast_neg]
  ring

@[simp] theorem self (x : α → ℝ) : B.apply x x = 0 := by linarith [B.flip x x]

theorem row_eval (x y : α → ℝ) : ∑ j, B.row x j * y j = 2 * B.apply x y := by
  rw [apply, mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

variable {B}

omit [Fintype α] in
theorem Bounded.nonneg (h : B.Bounded D) : 0 ≤ D := by
  obtain ⟨i, j, _⟩ := B.nonzero
  exact (abs_nonneg _).trans (h i j)

theorem Bounded.column (h : B.Bounded D) (W : α → ℝ) : HasColumn W (B.row W) (2 * D) := by
  obtain ⟨i,j,hn⟩ := B.nonzero
  refine ⟨j, fun t => 2 * B.M t j, ?_, ?_, ?_⟩
  · intro hm
    have hh : 2 * B.M i j = 0 := congrFun hm i
    exact hn (by omega)
  · intro t
    rw [Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (h t j) (by norm_num)
  · rw [row, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    push_cast
    ring

theorem Bounded.eval (h : B.Bounded D) (hK : 0 ≤ K)
    {x y : α → ℝ} (hx : ∀ i, |x i| ≤ K) (hy : ∀ i, |y i| ≤ K) :
    |B.apply x y| ≤ (Fintype.card α : ℝ) ^ 2 * D * K ^ 2 := by
  have hD := h.nonneg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : α, (∑ _i : α, D * K) * K := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans ?_) (hy j) (abs_nonneg _) (by positivity)
      exact sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (h i j) (hx i) (abs_nonneg _) hD
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Bracket

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Correction
/-!
# The central equation in corrected coordinates

The alternating group law is expanded exactly. All remaining
nonconstant errors consist of three bilinear terms in bounded vectors
and the central coordinate of the left error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {B : Bracket α} {W x y c e : α → ℝ} {K D u Δ z w g b : ℝ}

/-- Horizontal residual in a chart. -/
def chartResidual (W : α → ℝ) (u : ℝ) (x : α → ℝ) := x - u • W

/-- Central coordinate after left translation by the negative residual. -/
def corrected (B : Bracket α) (W : α → ℝ) (u : ℝ) (x : α → ℝ) (z : ℝ) :=
  z + u * B.apply W x

omit [Fintype α] in
theorem chartResidual_add (W : α → ℝ) (u : ℝ) (x : α → ℝ) :
    chartResidual W u x + u • W = x := sub_add_cancel _ _

theorem corrected_eq (B : Bracket α) (W : α → ℝ) (u : ℝ) (x : α → ℝ) (z : ℝ) :
    corrected B W u x z = z - B.apply (chartResidual W u x) (u • W) := by
  have hh : B.apply (chartResidual W u x) W = B.apply x W := by
    have hl := B.add_left (chartResidual W u x) (u • W) W
    rw [chartResidual_add, B.smul_left, B.self, mul_zero, add_zero] at hl
    exact hl.symm
  rw [corrected, B.smul_right, hh, B.flip x W]
  ring

theorem corrected_relation (hxy : x = e + y + c)
    (hz : z - w = b + g + B.apply e y + B.apply (e + y) c)
    (W : α → ℝ) (u Δ : ℝ) :
    let v := chartResidual W Δ c
    let r := chartResidual W (u-Δ) y
    corrected B W u x z - corrected B W (u-Δ) y w -
      (b - Δ * B.apply W v) - (∑ t, B.row W t * v t) * u =
        g + B.apply e r + B.apply e v + B.apply r v := by
  let v := chartResidual W Δ c
  let r := chartResidual W (u-Δ) y
  have hy : y = r + (u - Δ) • W := (chartResidual_add W (u-Δ) y).symm
  have hc : c = v + Δ • W := (chartResidual_add W Δ c).symm
  change corrected B W u x z - corrected B W (u-Δ) y w -
      (b - Δ * B.apply W v) - (∑ t, B.row W t * v t) * u =
        g + B.apply e r + B.apply e v + B.apply r v
  rw [corrected, corrected, B.row_eval, hxy, hy, hc]
  rw [hy, hc] at hz
  simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, B.self] at hz ⊢
  rw [B.flip e W, B.flip r W] at hz
  linear_combination hz

def driftError (r : ℕ) (D K : ℝ) := K + 3 * ((r : ℝ) ^ 2 * D * K ^ 2)

theorem corrected_bound (hB : B.Bounded D) (hK : 0 ≤ K)
    (hxy : x = e + y + c) (hz : z - w = b + g + B.apply e y + B.apply (e + y) c)
    (he : ∀ t, |e t| ≤ K) (hg : |g| ≤ K)
    (hy : ∀ t, |chartResidual W (u - Δ) y t| ≤ K)
    (hc : ∀ t, |chartResidual W Δ c t| ≤ K) :
    |corrected B W u x z - corrected B W (u-Δ) y w -
      (b - Δ * B.apply W (chartResidual W Δ c)) -
      (∑ t, B.row W t * chartResidual W Δ c t) * u| ≤ driftError (Fintype.card α) D K := by
  rw [corrected_relation hxy hz W u Δ]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (hB.eval hK hy hc)).trans ?_
  refine (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hg (hB.eval hK he hy)))
    (hB.eval hK he hc)) le_rfl).trans ?_
  unfold driftError
  exact le_of_eq (by ring)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ExpGraph
/-!
# Horizontal obstruction for exponential charts

The displacement is precisely the logarithm of the ratio of
the labelled positions. The approximation step uses the A+3 samples
required to descend in the polynomial degree.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J N A : ℕ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {Z : ι → ℝ → ℝ}
  {W L : α → ℝ} {D K F R Y Q : ℝ}

/-- Exponential charts together with their prescribed affine edge drifts.
Only the A+3 consecutive integer samples 0 through A+2 are used. -/
structure ExpGraph (N A : ℕ) (W L : α → ℝ) (K F Y : ℝ) (X : ι → ℝ)
    (Z : ι → ℝ → ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  chart : ∀ i ∈ V, ExpChart N A Y (Z i)
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
    ∃ (v : α → ℝ) (b : ℝ), EdgeLift W K (delta Y X i j p q) v ∧
      ∀ t ∈ range (A+2+1), |Z i t - Z j ((t : ℝ) - delta Y X i j p q) - b -
        (∑ r, L r * v r) * t| ≤ F

theorem ExpGraph.approximate (h : ExpGraph N A W L K F Y X Z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) :
    ∃ P : ι → Polynomial ℝ, ChartGraph (A+2) W L K (F + 2 * chartApproxError N A) Y X P E V := by
  have hv : ∀ i, ∃ p : Polynomial ℝ, p.natDegree ≤ A+2 ∧
      ∀ u, i ∈ V → |u| ≤ ((A+3 : ℕ) : ℝ) → |Z i u - p.eval u| ≤ chartApproxError N A := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨p, hdeg, hu⟩ := (h.chart i hi).approximate hp.hY hN
      exact ⟨p, hdeg, fun u _ => hu u⟩
    · exact ⟨0, by simp, fun u h => (hi h).elim⟩
  choose P hdeg hu using hv
  refine ⟨P, fun i _ => hdeg i, ?_⟩
  intro i hi j hj p q hpq
  obtain ⟨v, b, hv, he⟩ := h.edge i hi j hj hpq
  refine ⟨v, b, hv, ?_⟩
  intro t ht
  have ht' : (t : ℝ) + 1 ≤ ((A+3 : ℕ) : ℝ) := by
    exact_mod_cast (mem_range.mp ht)
  have h₁ : |(t : ℝ)| ≤ ((A+3 : ℕ) : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have h₂ : |(t : ℝ) - delta Y X i j p q| ≤ ((A+3 : ℕ) : ℝ) :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [delta_small hp hpq])
  have hx := hu i _ hi h₁
  have hy := hu j _ hj h₂
  have hh := he t ht
  rw [abs_le] at hx hy hh ⊢
  constructor <;> linarith

theorem ExpGraph.obstruction (h : ExpGraph N A W L K F Y X Z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hF : 0 < F) (hc : HasColumn W L D)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max D (2 * R + 2))
      (max (chartMargin A R (F + 2 * chartApproxError N A)) (2 * R + 1)) := by
  obtain ⟨P, hg⟩ := h.approximate hp hN
  have hf := chartApproxError_nonneg N A
  exact hg.obstruction hp hs (by positivity) hc hd

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartCoordinates
/-!
# Polynomial coordinates and the logarithmic chart

At positive indices only, bound the coefficients after rescaling by
the local center. The change of coordinates turns the edge dilation
into a translation by the exact logarithmic displacement.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {B : Bracket α} {W : α → ℝ} {Y h x : ℝ} {N A : ℕ}

/-- A coordinate polynomial expressed through degree N. -/
def coeffEval (N : ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range (N+1), a i * t ^ i

def vectorEval (N : ℕ) (a : ℕ → α → ℝ) (t : ℝ) :=
  fun j => coeffEval N (fun i => a i j) t

def chartPoint (h x Y u : ℝ) : ℝ := h * x * Real.exp (u / Y)

def chartValue (B : Bracket α) (W : α → ℝ) (N : ℕ)
    (v : ℕ → α → ℝ) (z : ℕ → ℝ) (h x Y u : ℝ) : ℝ :=
  corrected B W u (vectorEval N v (chartPoint h x Y u)) (coeffEval N z (chartPoint h x Y u))

theorem Bracket.eval_vector (B : Bracket α) (W : α → ℝ) (N : ℕ) (v : ℕ → α → ℝ) (t : ℝ) :
    B.apply W (vectorEval N v t) = ∑ i ∈ range (N+1), B.apply W (v i) * t ^ i := by
  simp only [apply, vectorEval, coeffEval]
  conv_lhs =>
    arg 2
    ext j
    rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- A coefficient restriction only at positive indices. -/
def ChartHeight (B : Bracket α) (W : α → ℝ) (N A : ℕ) (h x Y : ℝ)
    (v : ℕ → α → ℝ) (z : ℕ → ℝ) : Prop :=
  ∀ i ∈ range (N+1), i ≠ 0 →
    |z i * (h*x)^i| ≤ Y ^ A ∧ |B.apply W (v i) * (h*x)^i| ≤ Y ^ A

theorem ChartHeight.chart {v : ℕ → α → ℝ} {z : ℕ → ℝ}
    (hh : ChartHeight B W N A h x Y v z) :
    ExpChart N A Y (chartValue B W N v z h x Y) := by
  refine ⟨fun i => z i * (h*x)^i, fun i => B.apply W (v i) * (h*x)^i, hh, ?_⟩
  intro u
  rw [chartValue, corrected, B.eval_vector, coeffEval, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [chartPoint, mul_pow, ← Real.exp_nat_mul, show (i : ℝ) / Y * u = i * (u/Y) by ring]
  ring

theorem chartPoint_shift (h : ℝ) {p q : ℕ} {x y u : ℝ}
    (hY : 0 < Y) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    chartPoint h y Y (u - Y * Real.log ((q * y) / (p * x))) =
      p * (chartPoint h x Y u / q) := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [chartPoint, chartPoint, sub_div, mul_div_cancel_left₀ _ hY.ne', Real.exp_sub,
    Real.exp_log (by positivity)]
  field_simp

theorem chartPoint_right (h x Y u : ℝ) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) * (chartPoint h x Y u / q) = chartPoint h x Y u :=
  mul_div_cancel₀ _ (by positivity)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearEval
/-!
# Central identities after rational clearance

After removing the lifted positive coefficients the right factor keeps
its original constant. Evaluation commutes with this replacement exactly.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {ι : Type*} {V : Finset ι} {E : Edges ι}
  {N M l : ℕ} {H U : ℝ} {z β : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}

def rightEval (N : ℕ) (D : ℕ → ℤ) (t : ℝ) := coeffEval N (fun i => (D i : ℝ)) t

theorem Cleared.eval (h : Cleared N M l U H z τ E V β)
    {x y : ι} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (hpq : (p,q) ∈ E x y)
    {D : ℕ → ℤ} (hD : LiftedFactor N M H z τ x y p q D) (t : ℝ) :
    coeffEval N (β x) (q * t) - coeffEval N (β y) (p * t) =
      coeffEval N (z x) (q * t) - coeffEval N (z y) (p * t) - rightEval N D t + D 0 := by
  have h₀ : (D 0 : ℝ) = ∑ i ∈ range (N+1), if i = 0 then (D 0 : ℝ) else 0 := by simp
  unfold rightEval coeffEval
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, h₀, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hi₀ : i = 0
  · subst i
    simp [h.constant]
  · rw [ite_eq_right hi₀, add_zero, mul_pow, mul_pow]
    have he := h.preserved x hx y hy hpq D hD i (Nat.pos_of_ne_zero hi₀)
      (Nat.le_of_lt_succ (mem_range.mp hi))
    linear_combination t ^ i * he

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.HorizontalForm
/-!
# Returning to the original time interval

A small integer combination of the logarithmic horizontal direction
controls the same combination of the original polynomial coordinates
on the entire local interval.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {W : α → ℝ} {D L h x Y t K : ℝ} {N : ℕ}

def localTime (h x Y t : ℝ) : ℝ := Y * Real.log (t / (h*x))

theorem localTime_bound (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ h) : |localTime h x Y t| ≤ 2 := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have htx : h * (Y/2) ≤ t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  have hxx : h * (Y/2) ≤ h*x := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) htx
  rw [localTime, abs_mul, abs_of_pos hY₀, Real.log_div ht₀.ne' (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le (by positivity) htx hxx).trans
    (div_le_div_of_nonneg_right ht (by positivity))) hY₀.le).trans ?_
  exact le_of_eq (by field_simp)

theorem localTime_point (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ h) : chartPoint h x Y (localTime h x Y t) = t := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have ht₀ : 0 < t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  rw [chartPoint, localTime, mul_div_cancel_left₀ _ hY₀.ne', Real.exp_log (by positivity),
    mul_div_cancel₀ _ (by positivity)]

def formSize (r : ℕ) (D L K : ℝ) : ℝ := (r : ℝ) * D * K + 2 * L

theorem form_bound (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    {m : α → ℤ} (hm : ∀ r, |(m r : ℝ)| ≤ D) (hD : 0 ≤ D)
    (hL : |∑ r, (m r : ℝ) * W r| ≤ L)
    {v : ℕ → α → ℝ} (hv : ∀ u, |u| ≤ 2 →
      ∀ r, |chartResidual W u (vectorEval N v (chartPoint h x Y u)) r| ≤ K)
    (ht : |t - h*x| ≤ h) :
    |∑ r, (m r : ℝ) * vectorEval N v t r| ≤ formSize (Fintype.card α) D L K := by
  let u := localTime h x Y t
  have hu := localTime_bound hY hx hh ht
  have hf := hv u hu
  rw [show chartPoint h x Y u = t from localTime_point hY hx hh ht] at hf
  let e := chartResidual W u (vectorEval N v t)
  have he : ∀ r, vectorEval N v t r = e r + u * W r :=
    fun r => (sub_add_cancel _ _).symm
  have hid : (∑ r, (m r : ℝ) * vectorEval N v t r) =
      (∑ r, (m r : ℝ) * e r) + u * ∑ r, (m r : ℝ) * W r := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [he r]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : α, D * K := by
        exact sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hm i) (hf i) (abs_nonneg _) hD
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  · rw [abs_mul]
    exact mul_le_mul hu hL (abs_nonneg _) (by norm_num)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.CentralDiff
/-!
# Recovering central coefficient errors from real comparisons

The physical comparison polynomial has degree bounded by the supplied
coordinate and right-factor degrees. Its coefficients follow from a
bound on the original short window.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N : ℕ} {z w : ℕ → ℝ} {p q : ℕ} {D : ℕ → ℤ} {H c r Z : ℝ}

/-- Physical left side of the comparison after subtracting its right
polynomial in the original time variable. -/
def centralDiff (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) : ℝ[X] :=
  ∑ i ∈ range (N+1), C ((q : ℝ)^i * z i - (p : ℝ)^i * w i - D i) * X ^ i

theorem centralDiff_degree (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) :
    (centralDiff N z w p q D).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem centralDiff_eval (N : ℕ) (z w : ℕ → ℝ) (p q : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    (centralDiff N z w p q D).eval t =
      coeffEval N z (q*t) - coeffEval N w (p*t) - rightEval N D t := by
  rw [centralDiff, eval_finsetSum, rightEval, coeffEval, coeffEval, coeffEval,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, mul_pow]
  ring

theorem centralDiff_bound (hh : 0 ≤ H) (hr : 1 ≤ r)
    (hv : ∀ t : ℝ, |t - c| ≤ r →
      |coeffEval N z (q*t) - coeffEval N w (p*t) - rightEval N D t| ≤ H)
    (hc : (N : ℝ) + |c| ≤ Z) (hZ : 1 ≤ Z) {i : ℕ} (hi : i ≤ N) :
    |(q : ℝ)^i * z i - (p : ℝ)^i * w i - D i| ≤ remoteCost N Z H := by
  have he := window_coeff (centralDiff_degree N z w p q D) hh hr
    (fun s hs => by rw [centralDiff_eval]; exact hv s hs) hc hZ hi
  simpa only [centralDiff, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, mem_range, Nat.lt_succ_of_le hi, ite_true] using he

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.CentralGraph
/-!
# From central comparisons to corrected exponential charts

A constant integral right horizontal factor and a constant real central
factor suffice. Only finitely many bounded-error comparisons are needed.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] {J N A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {D K R h Y Q : ℝ}

/-- Comparison with a constant right factor and a bounded left factor
at common parameter t. -/
def CentralComparison (B : Bracket α) (N : ℕ)
    (vx vy : ℕ → α → ℝ) (zx zy : ℕ → ℝ) (p q : ℕ) (c : α → ℝ) (b K t : ℝ) : Prop :=
  ∃ (e : α → ℝ) (g : ℝ), (∀ r, |e r| ≤ K) ∧ |g| ≤ K ∧
    vectorEval N vx (q * t) = e + vectorEval N vy (p * t) + c ∧
    coeffEval N zx (q * t) - coeffEval N zy (p * t) = b + g +
      B.apply e (vectorEval N vy (p * t)) + B.apply (e + vectorEval N vy (p * t)) c

structure CentralGraph (B : Bracket α) (W : α → ℝ) (N A : ℕ) (K h Y : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  height : ∀ i ∈ V, ChartHeight B W N A h (X i) Y (v i) (z i)
  horizontal : ∀ i ∈ V, ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N (v i) (chartPoint h (X i) Y u)) r| ≤ K
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (b : ℝ),
      (∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ K) ∧
      ∀ t ∈ range (A+2+1),
        CentralComparison B N (v i) (v j) (z i) (z j) p q (fun r => c r) b K
          (chartPoint h (X i) Y t / q)

theorem CentralGraph.expGraph (g : CentralGraph B W N A K h Y X v z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D) (hK : 0 ≤ K) :
    ExpGraph N A W (B.row W) K (driftError (Fintype.card α) D K) Y X
      (fun i => chartValue B W N (v i) (z i) h (X i) Y) E V := by
  refine ⟨fun i hi => (g.height i hi).chart, ?_⟩
  intro i hi j hj p q hpq
  obtain ⟨c, b, hc, he⟩ := g.edge i hi j hj hpq
  let C := fun r => (c r : ℝ)
  let Δ := delta Y X i j p q
  refine ⟨chartResidual W Δ C, b - Δ * B.apply W (chartResidual W Δ C),
    ⟨hc, fun r => ⟨c r, ?_⟩⟩, ?_⟩
  · change (c r : ℝ) - Δ * W r + W r * Δ = c r
    ring
  intro t ht
  obtain ⟨hp', hq'⟩ := hp.labels hpq
  have hp₀ := (hp.primes p hp').pos
  have hq₀ := (hp.primes q hq').pos
  have hs : chartPoint h (X j) Y ((t : ℝ) - Δ) =
      p * (chartPoint h (X i) Y t / q) :=
    chartPoint_shift h hp.ypos hp₀ hq₀ (hp.xpos i) (hp.xpos j)
  obtain ⟨e, a, he', ha, hxy, hz⟩ := he t ht
  rw [chartPoint_right _ _ _ _ hq₀, ← hs] at hxy hz
  have ht' : (t : ℝ) + 1 ≤ ((A+3 : ℕ) : ℝ) := by exact_mod_cast mem_range.mp ht
  have ht'' : |(t : ℝ) - Δ| ≤ ((A+3 : ℕ) : ℝ) :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      unfold Δ
      linarith [delta_small hp hpq])
  exact corrected_bound hB hK hxy hz he' ha (g.horizontal j hj _ ht'') hc

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartWindow
/-!
# The comparison window and logarithmic time

The opposite vertex stays in a fixed logarithmic window on the
original comparison interval. Required samples at larger bounded times
lie within a fixed enlargement.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {ι : Type*} {X : ι → ℝ} {E : Edges ι} {P : Finset ℕ} {h Y Q u t x Z : ℝ}
  {i j : ι} {p q : ℕ}

theorem chartPoint_window (hy : 0 < Y) (hx : 0 < x) (hx' : x ≤ 2 * Y)
    (hh : 0 < h) (hu : |u| ≤ Z) (hZ : Z ≤ Y) :
    |chartPoint h x Y u - h*x| ≤ 4 * Z * h := by
  have hZ₀ := (abs_nonneg _).trans hu
  have hu' : |u / Y| ≤ Z / Y := by
    rw [abs_div, abs_of_pos hy]
    exact div_le_div_of_nonneg_right hu hy.le
  have h₁ := hu'.trans ((div_le_one hy).mpr hZ)
  have he := (Real.abs_exp_sub_one_le h₁).trans
    (mul_le_mul_of_nonneg_left hu' (by norm_num))
  have hid : chartPoint h x Y u - h*x = h * x * (Real.exp (u/Y) - 1) := by
    unfold chartPoint; ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < h * x)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx' hh.le) he (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem chartPoint_div_window (hp : Positions E X P Y Q) (hh : 0 < h)
    (hq : q ∈ P) (i : ι) (hu : |u| ≤ Z) (hZ : Z ≤ Y) :
    |chartPoint h (X i) Y u / q - h * X i / q| ≤ 4 * Z * (h / Q) := by
  have hQ := hp.qpos
  have hq' := (hp.band q hq).1
  have hZ₀ := (abs_nonneg _).trans hu
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), ← mul_div_assoc]
  exact div_le_div₀ (by positivity)
    (chartPoint_window hp.ypos (hp.xpos i) (hp.scale i).2 hh hu hZ) hQ hq'

theorem opposite_window (hp : Positions E X P Y Q) (hh : 0 < h) (he : (p,q) ∈ E i j)
    (ht : |t - h * X i / q| ≤ h / Q) : |p * t - h * X j| ≤ 3 * h := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hQ := hp.qpos
  have hq₀ := hQ.trans_le (hp.band q hq').1
  have ha : |(p : ℝ) * (t - h * X i / q)| ≤ 2 * h := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul (hp.band p hp').2 ht (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp))
  have hb : |h * ((p : ℝ) * X i - q * X j) / q| ≤ h := by
    rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hq₀, div_le_iff₀ hq₀]
    exact mul_le_mul_of_nonneg_left ((hp.loc he).trans (by linarith [(hp.band q hq').1])) hh.le
  have hid : p * t - h * X j =
      (p : ℝ) * (t - h * X i / q) + h * ((p : ℝ) * X i - q * X j) / q := by
    field_simp
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

theorem localTime_extended (hY : 12 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ 3*h) :
    |localTime h x Y t| ≤ 4 ∧ chartPoint h x Y (localTime h x Y t) = t := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have htx : h * (3 * Y / 4) ≤ t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  have hxx : h * (3 * Y / 4) ≤ h*x := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) htx
  constructor
  · rw [localTime, abs_mul, abs_of_pos hY₀, Real.log_div ht₀.ne' (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le (by positivity) htx hxx).trans
      (div_le_div_of_nonneg_right ht (by positivity))) hY₀.le).trans ?_
    exact le_of_eq (by field_simp)
  · rw [chartPoint, localTime, mul_div_cancel_left₀ _ hY₀.ne', Real.exp_log (by positivity),
      mul_div_cancel₀ _ (by positivity)]

theorem edge_center_le (hp : Positions E X P Y Q) (hh : 0 < h) (hh' : h ≤ Y)
    (hq : q ∈ P) (i : ι) :
    |h * X i / q| ≤ 2 * Y ^ 2 := by
  have hq' : 1 ≤ (q : ℝ) := hp.hQ.trans (hp.band q hq).1
  have hx := hp.xpos i
  rw [abs_of_nonneg (by positivity : 0 ≤ h * X i / q)]
  refine (div_le_self (by positivity) hq').trans ?_
  exact (mul_le_mul hh' (hp.scale i).2 hx.le hp.ypos.le).trans (le_of_eq (by ring))

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PolynomialEdge
/-!
# Polynomial comparison edges

The left factors are degree-bounded but may vary with both labels.
Their bounds extend to the finite enlarged window by interpolation.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α : Type*} [Fintype α] {B : Bracket α} {N : ℕ}
  {vx vy : ℕ → α → ℝ} {zx zy : ℕ → ℝ} {p q : ℕ} {c : α → ℤ} {D : ℕ → ℤ}
  {K b r t Z : ℝ}

/-- Polynomial left factor and the exact group identity. The bound on
the left factor is imposed only on the original comparison window. -/
structure PolynomialEdge (B : Bracket α) (N : ℕ)
    (vx vy : ℕ → α → ℝ) (zx zy : ℕ → ℝ) (p q : ℕ)
    (c : α → ℤ) (D : ℕ → ℤ) (K b r : ℝ) where
  e : α → Polynomial ℝ
  g : Polynomial ℝ
  edeg : ∀ i, (e i).natDegree ≤ N
  gdeg : g.natDegree ≤ N
  esmall : ∀ t : ℝ, |t - b| ≤ r → ∀ i, |(e i).eval t| ≤ K
  gsmall : ∀ t : ℝ, |t - b| ≤ r → |g.eval t| ≤ K
  horizontal : ∀ t : ℝ, vectorEval N vx (q * t) =
    (fun i => (e i).eval t) + vectorEval N vy (p * t) + fun i => (c i : ℝ)
  central : ∀ t : ℝ,
    coeffEval N zx (q * t) - coeffEval N zy (p * t) = rightEval N D t + g.eval t +
      B.apply (fun i => (e i).eval t) (vectorEval N vy (p * t)) +
      B.apply ((fun i => (e i).eval t) + vectorEval N vy (p * t)) (fun i => c i)

theorem PolynomialEdge.comparison
    (e : PolynomialEdge B N vx vy zx zy p q c D K b r) (ht : |t - b| ≤ r) :
    CentralComparison B N vx vy zx zy p q (fun i => c i) (rightEval N D t) K t :=
  ⟨_, _, e.esmall t ht, e.gsmall t ht, e.horizontal t, e.central t⟩

theorem PolynomialEdge.enlarge
    (e : PolynomialEdge B N vx vy zx zy p q c D K b r) (hK : 0 ≤ K) (hr : 0 < r)
    (ht : |t - b| ≤ Z * r) (hZ : 1 ≤ Z)
    {K' : ℝ} (hm : windowCost N * K * (((N : ℝ) + 1) * Z) ^ N ≤ K') :
    CentralComparison B N vx vy zx zy p q (fun i => c i) (rightEval N D t) K' t :=
  ⟨fun i => (e.e i).eval t, e.g.eval t,
    fun i => (window_extension (e.edeg i) hK hr (fun s hs => e.esmall s hs i) ht hZ).trans hm,
    (window_extension e.gdeg hK hr e.gsmall ht hZ).trans hm, e.horizontal t, e.central t⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.CentralObstruction
/-!
# Terminal obstruction after the central lift

The size of the obstruction is explicit, as are the graph density,
height and inverse-polynomial loss required for this step.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J N A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {D K R h Y Q : ℝ}

/-- The size of a central comparison error after correction and truncation. -/
def centralLoss (r N A : ℕ) (D K : ℝ) :=
  driftError r D K + 2 * chartApproxError N A

def centralMargin (r N A : ℕ) (D K R : ℝ) :=
  max (chartMargin A R (centralLoss r N A D K)) (2 * R + 1)

theorem CentralGraph.obstruction (g : CentralGraph B W N A K h Y X v z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) (hK : 1 ≤ K)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max (2 * D) (2 * R + 2))
      (centralMargin (Fintype.card α) N A D K R) := by
  have hK' := zero_lt_one.trans_le hK
  have hD := hB.nonneg
  exact (g.expGraph hp hB hK'.le).obstruction hp hN hs
    (by unfold driftError; positivity) (hB.column W) hd

/-- Uniform terminal geometry for bounded degree and polynomial height,
including the actual sharp prime interval and its logarithmic cutoff. -/
theorem eventually_central_obstruction (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α ι : Type*} [Fintype α] (B : Bracket α) (W : α → ℝ) (J N A : ℕ) (D h : ℝ)
      (E : Edges ι) (V : Finset ι) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ),
      (Fintype.card α : ℝ) ≤ Y → (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      (∀ t, |W t| ≤ Y ^ C) → B.Bounded D →
      Positions E X (dyadicPrimes Q) Y Q → CentralGraph B W N A K h Y X v z E V →
      ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V →
      HorizontalObstruction W (max (2 * D) (2 * R + 2))
        (centralMargin (Fintype.card α) N A D K R) := by
  filter_upwards [eventually_stripBudget hGRH C hC] with Y hs
  intro Q K R hQ₁ hQ₂ hK hRY α ι _ B W J N A D h E V X v z hα hN hJ hR hW hB hp g hd
  exact g.obstruction hp hB hN hK (fun hg => hs Q K R hQ₁ hQ₂ hK hRY W J hα hJ hR hg hW) hd

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LiftedGraph
/-!
# Terminal geometry from lifted central comparisons

The integer coefficient adjustment appears only in divisibility.
The graph and every prescribed comparison survive clearance with exactly
the same horizontal and left factors.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {J N A M l : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K R h U H Y Q : ℝ}

/-- The output conditions at the last central lift. The original
polynomials and prescribed integer right factors are unchanged.
Only positive right coefficients enter the precision assumptions. -/
structure LiftedGraph (B : Bracket α) (W : α → ℝ) (N A M : ℕ) (K H h Y : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  horizontal : ∀ i ∈ V, ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N (v i) (chartPoint h (X i) Y u)) r| ≤ K
  edge : ∀ ⦃i j p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ), LiftedFactor N M H z τ i j p q D ∧
      (∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ K) ∧
      ∀ t ∈ range (A+2+1),
        let s := chartPoint h (X i) Y t / q
        CentralComparison B N (v i) (v j) (z i) (z j) p q (fun r => c r) (rightEval N D s) K s

def ClearanceHeight (B : Bracket α) (W : α → ℝ) (N A l : ℕ) (h Y U H : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι) : Prop :=
  ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 →
    residueBound l U H * |(h * X i)^j| ≤ Y ^ A ∧
      |B.apply W (v i j) * (h * X i)^j| ≤ Y ^ A

theorem LiftedGraph.clear (g : LiftedGraph B W N A M K H h Y X v z τ E V)
    (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hheight : ClearanceHeight B W N A l h Y U H X v V) :
    ∃ β, CentralGraph B W N A K h Y X v β E V := by
  have he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
      ∃ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D := by
    intro x y p q hpq
    obtain ⟨_, D, hD, _⟩ := g.edge hpq
    exact ⟨D, hD⟩
  obtain ⟨β, hβ⟩ := hb.clear he
  refine ⟨β, ?_, g.horizontal, ?_⟩
  · intro i hi j hj hj₀
    obtain ⟨hb', hv⟩ := hheight i hi j hj hj₀
    refine ⟨?_, hv⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (hβ.bound i hi j (Nat.pos_of_ne_zero hj₀) (Nat.le_of_lt_succ (mem_range.mp hj)))
      (abs_nonneg _)).trans hb'
  · intro i hi j hj p q hpq
    obtain ⟨c, D, hD, hc, hcomp⟩ := g.edge hpq
    refine ⟨c, (D 0 : ℝ), hc, ?_⟩
    intro t ht
    obtain ⟨e, a, he, ha, hv, hz⟩ := hcomp t ht
    refine ⟨e, a, he, ha, hv, ?_⟩
    rw [hβ.eval hi hj hpq hD, hz]
    ring

theorem LiftedGraph.obstruction (g : LiftedGraph B W N A M K H h Y X v z τ E V)
    (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hheight : ClearanceHeight B W N A l h Y U H X v V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) (hK : 1 ≤ K)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max (2 * D) (2 * R + 2))
      (centralMargin (Fintype.card α) N A D K R) := by
  obtain ⟨β, hg⟩ := g.clear hb hheight
  exact hg.obstruction hp hB hN hK hs hd

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.RawGraph
/-!
# Raw comparison graph at the terminal level

Central divisibility, polynomial comparisons and a horizontal chart
bound imply the hypotheses needed for rational clearance.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] {N M A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K h Y Q : ℝ}

def HorizontalControl (W : α → ℝ) (N A : ℕ) (K h Y x : ℝ) (v : ℕ → α → ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N v (chartPoint h x Y u)) r| ≤ K

/-- Every prescribed comparison, before rational clearance. The same
coefficient adjustment works on all of them. -/
structure RawGraph (B : Bracket α) (W : α → ℝ) (N A M : ℕ) (K h Y Q : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  support : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → i ∈ V ∧ j ∈ V
  horizontal : ∀ i ∈ V, HorizontalControl W N A K h Y (X i) (v i)
  edge : ∀ ⦃i j p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ),
      Nonempty (PolynomialEdge B N (v i) (v j) (z i) (z j) p q c D K (h * X i / q) (h/Q)) ∧
      ∀ s, 0 < s → s ≤ N →
        (M : ℤ)^s ∣ D s + (q : ℤ)^s * τ i s - (p : ℤ)^s * τ j s

omit [Fintype α] in
/-- Capping the horizontal coordinate anywhere on the comparison window. -/
theorem HorizontalControl.opposite {x t R : ℝ} {w : ℕ → α → ℝ}
    (hv : HorizontalControl W N A K h Y x w)
    (hA : 1 ≤ A) (hY : 12 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (hW : ∀ i, |W i| ≤ R) (ht : |t - h * x| ≤ 3 * h) :
    ∀ i, |vectorEval N w t i| ≤ K + 4 * R := by
  obtain ⟨hu, hpt⟩ := localTime_extended hY hx hh ht
  have hc : (4 : ℝ) ≤ ((A+3 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ A+3 by omega)
  have hb := hv _ (hu.trans hc)
  rw [hpt] at hb
  intro i
  let u := localTime h x Y t
  have hid : vectorEval N w t i =
      chartResidual W u (vectorEval N w t) i + u * W i :=
    (sub_add_cancel _ _).symm
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add (hb i) ?_)
  rw [abs_mul]
  exact mul_le_mul hu (hW i) (abs_nonneg _) (by norm_num)

variable {i j : ι} {p q : ℕ} {c : α → ℤ} {P : ℕ → ℤ}

/-- The edge horizontal constant tracks the exact logarithmic displacement. -/
theorem horizontal_edge (hp : Positions E X (dyadicPrimes Q) Y Q) (hh : 0 < h)
    (he : (p,q) ∈ E i j)
    (hc : PolynomialEdge B N (v i) (v j) (z i) (z j) p q c P K (h * X i / q) (h/Q))
    (hi : HorizontalControl W N A K h Y (X i) (v i))
    (hj : HorizontalControl W N A K h Y (X j) (v j)) :
    ∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ 3 * K := by
  have hQ := hp.qpos
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hp₀ := (hp.primes p hp').pos
  have hq₀ := (hp.primes q hq').pos
  let Δ := delta Y X i j p q
  have hd := delta_small hp he
  have ht : |0 - Δ| ≤ ((A+3 : ℕ) : ℝ) := by
    rw [zero_sub, abs_neg]
    exact hd.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A])
  have hs : chartPoint h (X j) Y (0 - Δ) =
      p * (chartPoint h (X i) Y 0 / q) :=
    chartPoint_shift h hp.ypos hp₀ hq₀ (hp.xpos i) (hp.xpos j)
  have hu : chartPoint h (X i) Y 0 = h * X i := by simp [chartPoint]
  have hw : |chartPoint h (X i) Y 0 / q - h * X i / q| ≤ h/Q := by
    rw [hu, sub_self, abs_zero]
    positivity
  have hrel := hc.horizontal (chartPoint h (X i) Y 0 / q)
  rw [chartPoint_right _ _ _ _ hq₀, ← hs] at hrel
  intro r
  have ha := hi 0 (by rw [abs_zero]; positivity) r
  have hb := hj _ ht r
  have hg := hc.esmall _ hw r
  have hr := congrFun hrel r
  simp only [chartResidual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    zero_mul, zero_sub, sub_zero] at ha hb hr
  rw [abs_le] at ha hb hg ⊢
  change -(3 * K) ≤ (c r : ℝ) - Δ * W r ∧ (c r : ℝ) - Δ * W r ≤ 3*K
  constructor <;> linarith

def windowError (r : ℕ) (D K R : ℝ) :=
  K + 2 * (r : ℝ)^2 * D * (4*K + 4*R)^2

theorem central_window {R : ℝ} (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hh : 0 < h) (hY : 12 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hB : B.Bounded D) (hW : ∀ t, |W t| ≤ R)
    (he : (p,q) ∈ E i j)
    (hc : PolynomialEdge B N (v i) (v j) (z i) (z j) p q c P K (h * X i / q) (h/Q))
    (hj : HorizontalControl W N A K h Y (X j) (v j))
    (hcv : ∀ t, |(c t : ℝ) - delta Y X i j p q * W t| ≤ 3 * K)
    {s : ℝ} (hs : |s - h * X i / q| ≤ h/Q) :
    |coeffEval N (z i) (q*s) - coeffEval N (z j) (p*s) - rightEval N P s| ≤
      windowError (Fintype.card α) D K R := by
  obtain ⟨e, g, he', hg, _, hz⟩ := hc.comparison hs
  let y := vectorEval N (v j) (p*s)
  have hy : ∀ t, |y t| ≤ K + 4 * R :=
    hj.opposite hA hY (hp.scale j).1 hh hW (opposite_window hp hh he hs)
  have hv : ∀ t, |(c t : ℝ)| ≤ 4*K + 4*R := by
    intro t
    have hm : |delta Y X i j p q * W t| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((delta_small hp he).trans (by norm_num))).trans
        (hW t)
    have ht := hcv t
    rw [abs_le] at hm ht ⊢
    constructor <;> linarith
  have h₁ := hB.eval (show 0 ≤ 4*K + 4*R by positivity) (x := e) (y := y)
    (fun t => (he' t).trans (by linarith)) (fun t => (hy t).trans (by linarith))
  have h₂ := hB.eval (show 0 ≤ 4*K + 4*R by positivity)
    (x := e+y) (y := fun r => (c r : ℝ))
    (fun t => (abs_add_le (e t) (y t)).trans (by linarith only [he' t, hy t, hK])) hv
  rw [hz, windowError, abs_le]
  rw [abs_le] at hg h₁ h₂
  unfold y at h₁ h₂
  constructor <;> linarith

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.RawBounds
/-!
# From original polynomial comparisons to the clearance hypotheses

No coefficient estimates for the central terms are assumed. They follow
from the window interpolation and the bounded horizontal residuals.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] {N M A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K h Y Q R : ℝ}

def enlargedError (N A : ℕ) (K : ℝ) :=
  max (3*K) (windowCost N * K * (((N : ℝ) + 1) * (4 * ((A+2 : ℕ) : ℝ))) ^ N)

def physicalError (r N : ℕ) (D K R Y : ℝ) :=
  remoteCost N ((N : ℝ) + 2 * Y^2) (windowError r D K R)

theorem enlargedError_ge (N A : ℕ) (hK : 0 ≤ K) : K ≤ enlargedError N A K :=
  le_trans (by linarith : K ≤ 3*K) (le_max_left _ _)

theorem physicalError_nonneg (r N : ℕ) (hD : 0 ≤ D) (hK : 0 ≤ K) (R Y : ℝ) :
    0 ≤ physicalError r N D K R Y := by
  have hw := windowCost_pos N
  unfold physicalError remoteCost windowError
  positivity

theorem RawGraph.lifted (g : RawGraph B W N A M K h Y Q X v z τ E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hh : Q ≤ h) (hh' : h ≤ Y)
    (hY : 12 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hAY : ((A+2 : ℕ) : ℝ) ≤ Y) (hB : B.Bounded D) (hW : ∀ t, |W t| ≤ R) :
    LiftedGraph B W N A M (enlargedError N A K)
      (physicalError (Fintype.card α) N D K R Y) h Y X v z τ E V := by
  have hQ := hp.qpos
  have hh₀ := hQ.trans_le hh
  have hrad : 1 ≤ h / Q := (one_le_div hQ).mpr hh
  have hd := hB.nonneg
  refine ⟨fun i hi u hu r =>
    (g.horizontal i hi u hu r).trans (enlargedError_ge _ _ hK), ?_⟩
  intro i j p q hpq
  obtain ⟨hi, hj⟩ := g.support hpq
  obtain ⟨c, P, ⟨e⟩, hdiv⟩ := g.edge hpq
  have hc := horizontal_edge hp hh₀ hpq e (g.horizontal i hi) (g.horizontal j hj)
  have hq := (hp.labels hpq).2
  refine ⟨c, P, ?_, fun r => (hc r).trans (le_max_left _ _), ?_⟩
  · intro s hs hsN
    refine ⟨hdiv s hs hsN, ?_⟩
    refine centralDiff_bound (H := windowError (Fintype.card α) D K R)
      (by unfold windowError; positivity) hrad
      (c := h * X i / q) (fun t ht =>
        central_window hp hh₀ hY hK hR hA hB hW hpq e (g.horizontal j hj) hc ht)
      (add_le_add le_rfl (edge_center_le hp hh₀ hh' hq i)) ?_ hsN
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · intro t ht
    have ht' : |(t : ℝ)| ≤ ((A+2 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
    exact e.enlarge hK (by positivity) (chartPoint_div_window hp hh₀ hq i ht' hAY)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]) (le_max_right _ _)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometryHeight
/-!
# Choosing one height exponent for real coordinates

A single exponent controls every positive coefficient after clearance.
The exponent depends on the degree and the input polynomial growth,
independently of the lift level and the vertex constants.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {N a M l : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ}
  {D h U H Y Q : ℝ}

/-- A common polynomial exponent for the real chart correction. -/
def geometryHeight (N a : ℕ) := 3 * a + 2 + 3 * N

theorem loop_residue_height (hY : 2 ≤ Y) (hH : 0 ≤ H)
    (hl : (l : ℝ) ≤ Y ^ a) (hu : loopBound l U ≤ Y ^ a) (hh : H ≤ Y ^ a) :
    residueBound l U H ≤ Y ^ (3 * a + 2) := by
  have hY₀ : 1 ≤ Y := by linarith
  have hp : 0 ≤ loopBound l U := by unfold loopBound; positivity
  have h₂ : 2 ≤ Y ^ 2 := by nlinarith
  calc
    _ ≤ (Y ^ 2 * Y ^ a * Y ^ a) * Y ^ a := by
      unfold residueBound
      gcongr
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

theorem point_height (hY : 2 ≤ Y) (hh₁ : 0 ≤ h) (hh₂ : h ≤ Y)
    {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ 2 * Y) {j : ℕ} (hj : j ≤ N) :
    |(h*x)^j| ≤ Y ^ (3 * N) := by
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ : 0 ≤ Y := by linarith
  have h₁ : h*x ≤ Y^3 := by
    exact (mul_le_mul hh₂ hx₂ hx₁ hY₀).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hY (sq_nonneg Y)])
  rw [abs_of_nonneg (by positivity : 0 ≤ (h*x)^j), pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h₁ j).trans
    (pow_le_pow_right₀ (one_le_pow₀ hY₁) hj)

theorem bracket_height (hY : 2 ≤ Y) (hr : (Fintype.card α : ℝ) ≤ Y)
    (hB : B.Bounded D) (hD : D ≤ Y ^ a)
    (hW : ∀ t, |W t| ≤ Y ^ a) {v : α → ℝ} (hv : ∀ t, |v t| ≤ Y ^ a) :
    |B.apply W v| ≤ Y ^ (3 * a + 2) := by
  have hY₀ : 0 < Y := by linarith
  have hD₀ := hB.nonneg
  refine (hB.eval (by positivity) hW hv).trans ?_
  calc
    _ ≤ Y ^ 2 * Y ^ a * (Y ^ a) ^ 2 := by gcongr
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem LoopBudget.height (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hY : 2 ≤ Y) (hr : (Fintype.card α : ℝ) ≤ Y)
    (hh₁ : 0 ≤ h) (hh₂ : h ≤ Y)
    (hl : (l : ℝ) ≤ Y ^ a) (hu : loopBound l U ≤ Y ^ a) (hH : H ≤ Y ^ a)
    (hB : B.Bounded D) (hD : D ≤ Y ^ a) (hW : ∀ t, |W t| ≤ Y ^ a)
    (hv : ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 → ∀ t, |v i j t| ≤ Y ^ a) :
    ClearanceHeight B W N (geometryHeight N a) l h Y U H X v V := by
  intro i hi j hj hj₀
  have hY₀ := hp.ypos
  have hx := point_height hY hh₁ hh₂ (hp.xpos i).le (hp.scale i).2
    (Nat.le_of_lt_succ (mem_range.mp hj))
  have hz := loop_residue_height hY hb.scale hl hu hH
  have hv' := bracket_height hY hr hB hD hW (hv i hi j hj hj₀)
  rw [geometryHeight, pow_add, abs_mul]
  exact ⟨mul_le_mul hz hx (abs_nonneg _) (by positivity),
    mul_le_mul hv' hx (abs_nonneg _) (by positivity)⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PhysicalPower
/-!
# Polynomial height and lift precision

The constants in the physical coefficient bound depend only on
horizontal dimension and degree. The multiplier after all central
rounds exceeds the actual rational separation threshold.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {r N b a l : ℕ} {D K R Y U H : ℝ}

/-- Common exponent for physical coefficients, denominator bounds and
the Taylor approximation input. -/
def physicalPower (N b : ℕ) := 3 * b + 14 * N + 3

def physicalConst (r N : ℕ) :=
  windowCost N ^ 2 * (1 + 128 * (r : ℝ)^2) * (((N : ℝ) + 1) * (N + 2 : ℝ)) ^ N

theorem physicalConst_pos (r N : ℕ) : 0 < physicalConst r N := by
  unfold physicalConst
  have := windowCost_pos N
  positivity

theorem physicalPower_base (N b : ℕ) : b ≤ physicalPower N b := by
  unfold physicalPower; omega

theorem physicalPower_exp (N b : ℕ) : exponent N ≤ physicalPower N b := by
  unfold physicalPower exponent; omega

theorem physicalPower_two (N b : ℕ) : 2 ≤ physicalPower N b := by
  unfold physicalPower; omega

theorem windowError_bound (r : ℕ) (hR : 1 ≤ R)
    (_hD₀ : 0 ≤ D) (hD : D ≤ R) (hK₀ : 0 ≤ K) (hK : K ≤ R) :
    windowError r D K R ≤ (1 + 128 * (r : ℝ)^2) * R ^ 3 := by
  have hr := zero_lt_one.trans_le hR
  have hk : K ≤ R ^ 3 := hK.trans
    (by simpa using pow_le_pow_right₀ hR (show 1 ≤ 3 by decide))
  calc
    _ ≤ R ^ 3 + 2 * (r : ℝ)^2 * R * (4*R + 4*R)^2 := by
      rw [windowError]
      gcongr
    _ = _ := by ring

theorem physicalError_height (hY : 1 ≤ Y) (hc : physicalConst r N ≤ Y)
    (hD₀ : 0 ≤ D) (hD : D ≤ Y^b) (hK₀ : 0 ≤ K) (hK : K ≤ Y^b) :
    physicalError r N D K (Y^b) Y ≤ Y ^ physicalPower N b := by
  have hy := zero_lt_one.trans_le hY
  have hw := windowCost_pos N
  have hr : 1 ≤ Y^b := one_le_pow₀ hY
  have hv := windowError_bound r hr hD₀ hD hK₀ hK
  have hv₀ : 0 ≤ windowError r D K (Y^b) := by unfold windowError; positivity
  have hz : (N : ℝ) + 2 * Y^2 ≤ ((N : ℝ) + 2) * Y^2 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hY)) le_rfl
  calc
    _ ≤ windowCost N * (windowCost N * ((1 + 128 * (r : ℝ)^2) * (Y^b)^3) *
        (((N : ℝ)+1) * (((N : ℝ)+2)*Y^2)) ^ N) := by
      unfold physicalError remoteCost
      gcongr
    _ = physicalConst r N * Y ^ (3*b + 2*N) := by
      unfold physicalConst
      rw [pow_add, pow_mul, pow_mul, ← mul_assoc ((N : ℝ) + 1), mul_pow]
      ring
    _ ≤ Y * Y ^ (3*b + 2*N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold physicalPower; omega)

theorem clearance_bound (hL : (l : ℝ) ≤ R) (hR : 1 ≤ R)
    (hU₀ : 0 ≤ U) (hU : U ≤ R) (hB : loopBound l U ≤ R)
    (hH₀ : 0 ≤ H) (hH : H ≤ R) : clearance l U H ≤ 7 * R ^ 6 := by
  have hR₀ := zero_lt_one.trans_le hR
  have hB₀ : 0 ≤ loopBound l U := by unfold loopBound; positivity
  have hH₄ := hH.trans (show R ≤ R ^ 4 by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by decide))
  have hH₆ := hH.trans (show R ≤ R ^ 6 by simpa using pow_le_pow_right₀ hR (show 1 ≤ 6 by decide))
  have hres : residueBound l U H ≤ 2 * R * R * R := by
    unfold residueBound
    gcongr
  have hh : 0 ≤ residueBound l U H := by unfold residueBound; positivity
  calc
    _ ≤ R ^ 2 * (R ^ 4 + 2 * R * (2 * R * R * R)) + 2 * R ^ 6 := by
      unfold clearance
      exact add_le_add (mul_le_mul (pow_le_pow_left₀ hB₀ hB 2)
        (add_le_add hH₄ (mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num))
          hres hh (by positivity))) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hH₆ (by norm_num))
    _ = _ := by ring

theorem scale_length_le {Q : ℝ} {n : ℕ} (h : Scale Y Q n) (ha : 2 ≤ a) :
    (length Y n : ℝ) ≤ Y ^ a := by
  have hh : (length Y n : ℝ) ≤ 5 * Y :=
    h.len.trans (mul_le_mul_of_nonneg_left (h.log_q.trans h.upper) (by norm_num))
  exact (hh.trans (by nlinarith [h.y16] : 5 * Y ≤ Y^2)).trans
    (pow_le_pow_right₀ (by linarith [h.y16]) ha)

theorem scale_precision {Q : ℝ} {n M : ℕ} (h : Scale Y Q n) (hN : exponent N ≤ a)
    (ha : 2 ≤ a) (hlog : 16 * (exponent a : ℝ) ≤ Real.log Y)
    (hm : Q ^ rounds Y ≤ (M : ℝ)) (hH₀ : 0 ≤ H) (hH : H ≤ Y ^ a) :
    clearance (length Y n) ((2 * Q)^N) H < M := by
  have hY : 1 ≤ Y := by linarith [h.y16]
  have hp := pow_le_pow_right₀ hY hN
  have hQ := h.qpos
  have hY₀ := h.ypos
  refine (clearance_bound (scale_length_le h ha) (one_le_pow₀ hY)
    (by positivity) ((h.prime_power N).trans hp) ((h.power_bound N).trans hp)
    hH₀ hH).trans_lt ?_
  calc
    _ < Y * (Y ^ a)^6 := mul_lt_mul_of_pos_right (by linarith [h.y16]) (by positivity)
    _ ≤ Y^(4 * exponent a + 2) := by
      rw [← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold exponent; omega)
    _ ≤ _ := h.multiplier hlog hm

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.HorizontalHeight
/-!
# Recovering all horizontal coefficients

The horizontal logarithmic approximation itself bounds the physical
coordinate polynomials. No outer coefficient estimates are required.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} {W : α → ℝ} {N A b : ℕ} {Y K h x : ℝ}
  {v : ℕ → α → ℝ}

/-- Cost of recovering a coefficient of one horizontal polynomial. -/
def horizontalCost (N : ℕ) :=
  windowCost N ^ 2 * 5 * (((N : ℝ) + 1) * (N + 2 : ℝ)) ^ N

theorem horizontal_height (N : ℕ) (hY : 1 ≤ Y) (hc : horizontalCost N ≤ Y) (b : ℕ) :
    remoteCost N ((N : ℝ) + 2 * Y^2) (5 * Y^b) ≤ Y ^ physicalPower N b := by
  have hy := zero_lt_one.trans_le hY
  have hw := windowCost_pos N
  have hz : (N : ℝ) + 2 * Y^2 ≤ ((N : ℝ) + 2) * Y^2 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hY)) le_rfl
  calc
    _ ≤ windowCost N * (windowCost N * (5 * Y^b) *
        (((N : ℝ)+1) * (((N : ℝ)+2)*Y^2)) ^ N) := by
      unfold remoteCost
      gcongr
    _ = horizontalCost N * Y ^ (b + 2*N) := by
      unfold horizontalCost
      rw [pow_add, pow_mul, ← mul_assoc ((N : ℝ) + 1), mul_pow]
      ring
    _ ≤ Y * Y ^ (b + 2*N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold physicalPower; omega)

theorem HorizontalControl.coeff (hv : HorizontalControl W N A K h Y x v)
    (hY : 12 ≤ Y) (hc : horizontalCost N ≤ Y) (hx : Y ≤ x) (hx' : x ≤ 2*Y)
    (hh : 1 ≤ h) (hh' : h ≤ Y) (hK : K ≤ Y^b) (hA : 1 ≤ A)
    (hW : ∀ t, |W t| ≤ Y ^ b) {i : ℕ} (hi : i ≤ N) (t : α) :
    |v i t| ≤ Y ^ physicalPower N b := by
  have hy : 1 ≤ Y := by linarith
  have hY₀ := zero_lt_one.trans_le hy
  have hh₀ := zero_lt_one.trans_le hh
  have hx₀ := hY₀.trans_le hx
  let z := fun j => v j t
  have he : ∀ s : ℝ, |s - h * x| ≤ h →
      |coeffEval N z (1*s) - coeffEval N 0 (1*s) - rightEval N 0 s| ≤ 5 * Y^b := by
    intro s hs
    have hm := hv.opposite hA hY hx hh₀ hW (hs.trans (by linarith)) t
    have hm' := hm.trans (show K + 4*Y^b ≤ 5*Y^b by linarith)
    simpa [vectorEval, coeffEval, rightEval, z] using hm'
  have hcenter : (N : ℝ) + |h * x| ≤ (N : ℝ) + 2 * Y^2 := by
    rw [abs_of_pos (by positivity : 0 < h*x)]
    exact add_le_add le_rfl ((mul_le_mul hh' hx' hx₀.le hY₀.le).trans (le_of_eq (by ring)))
  have he' := centralDiff_bound (p := 1) (q := 1) (D := 0) (w := 0) (z := z)
    (H := 5 * Y^b) (by positivity) hh (by simpa using he) hcenter
    (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) hi
  simpa [z] using he'.trans (horizontal_height N hy hc b)

end ArrayChowla.PrimeTwist.Spectrum
end
