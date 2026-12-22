import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A020Law
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A032Horizontal
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A037Raising

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Direct.Codes
/-! # Finite indexing of a family of polynomial orbits

Each family has one fixed observable. Combining finitely many families
retains a logarithmic entropy bound, with constants depending on the
chosen families. The zero word is added separately.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace ArrayChowla.Direct

/-- Logarithmic size parameter for the label sets. -/
noncomputable def size (h : ℕ) (η : ℝ) := 1 + log h + log (1 / η)

lemma one_le_size {h : ℕ} {η : ℝ} (hh : 2 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    1 ≤ size h η := by
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have h2 : 1 ≤ 1 / η := (le_div_iff₀ hη).mpr (by simpa)
  unfold size
  linarith [log_nonneg h1, log_nonneg h2]

/-- A label determines all values on an initial interval to the stated
accuracy. Labels need not be populated. -/
def LogCodes {X : Type*} (v : X → ℤ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ n : ℕ, log n ≤ C * size h η ∧
      ∃ label : X → Fin n, ∀ x y, label x = label y →
        ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η

/-- A collection of orbits with one common observable. -/
structure Family where
  Param : Type
  word : Param → ℤ → ℂ
  bounded : ∀ x t, ‖word x t‖ ≤ 1
  affine : ∀ x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word y n = word x (u + p * n)

namespace Family

variable {ι : Type*} (W : ι → Family)

abbrev Index := Option (Σ i, (W i).Param)

def value : Index W → ℤ → ℂ
  | none => 0
  | some ⟨i,x⟩ => (W i).word x

def source : Wave.Source where
  tests := Set.range (value W)
  zero := ⟨none, rfl⟩
  bound := by
    rintro _ ⟨_ | ⟨i,x⟩, rfl⟩ t
    · simp [value]
    · exact (W i).bounded x t
  affine := by
    rintro _ u p hp ⟨_ | ⟨i,x⟩, rfl⟩
    · exact ⟨none, rfl⟩
    · obtain ⟨y,hy⟩ := (W i).affine x u p hp
      exact ⟨some ⟨i,y⟩, funext hy⟩

lemma mem_source (i : ι) (x : (W i).Param) :
    (W i).word x ∈ (source W).tests := ⟨some ⟨i,x⟩, rfl⟩

theorem logCodes [Fintype ι] (hc : ∀ i, LogCodes (W i).word) :
    LogCodes (value W) := by
  choose C hC hlabels using hc
  let B := ∑ i, C i
  let K := (Fintype.card ι : ℝ) + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB : 0 ≤ B := sum_nonneg fun i _ => (hC i).le
  refine ⟨B + K, by linarith, ?_⟩
  intro h hh η hη hη1
  let R := size h η
  have hR : 1 ≤ R := one_le_size hh hη hη1
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  choose n hn tag htag using fun i => hlabels i h hh η hη hη1
  let Y := Option (Σ i, Fin (n i))
  let f : Index W → Y
    | none => none
    | some ⟨i,x⟩ => some ⟨i, tag i x⟩
  refine ⟨Fintype.card Y, ?_, (Fintype.equivFin Y) ∘ f, ?_⟩
  · apply (log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card Y)).mpr
    have hbound (i : ι) : (n i : ℝ) ≤ exp (B * R) := by
      apply le_exp_of_log_le
      exact (hn i).trans (mul_le_mul_of_nonneg_right
        (single_le_sum (f := C) (fun j _ => (hC j).le) (mem_univ i)) hR0)
    have h1 : 1 ≤ exp (B * R) := one_le_exp_iff.mpr (mul_nonneg hB hR0)
    have hK' : K ≤ exp (K * R) :=
      (le_mul_of_one_le_right (by linarith) hR).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ = (∑ i, (n i : ℝ)) + 1 := by simp [Y, Fintype.card_sigma]
      _ ≤ (∑ _i : ι, exp (B * R)) + exp (B * R) :=
        (add_le_add) (sum_le_sum fun i _ => hbound i) h1
      _ = exp (B * R) * K := by simp [K]; ring
      _ ≤ exp (B * R) * exp (K * R) := mul_le_mul_of_nonneg_left hK' (exp_pos _).le
      _ = _ := by rw [← exp_add, ← add_mul]
  · intro x y hxy t ht
    have he : f x = f y := (Fintype.equivFin Y).injective hxy
    rcases x with _ | ⟨i,x⟩ <;> rcases y with _ | ⟨j,y⟩
    · simpa only [value, sub_self, norm_zero] using hη.le
    · cases he
    · cases he
    · have hsig : (⟨i,tag i x⟩ : Σ i, Fin (n i)) = ⟨j,tag j y⟩ := Option.some.inj he
      obtain ⟨rfl,hxy'⟩ := Sigma.mk.inj hsig
      exact htag i x y (eq_of_heq hxy') t ht

end Family
end ArrayChowla.Direct
end

-- Chowla.Vertical.Progression
/-! # Freezing the arithmetic, interval and residue parameters -/

noncomputable section
noncomputable section
open Finset ArrayChowla.LocalSieve ArrayChowla.Minimax
open scoped BigOperators
namespace ArrayChowla.Vertical

variable {N J Q p q : ℕ} (b : Fin p) (hJ : 0 < J) (hq : 0 < q) (c : ℕ → Fin Q)

/-- Subdivide the local indices themselves into residue classes.
This also fixes the global residue and does not require that p be prime. -/
def cell (i : ℕ) : Fin Q × Fin J × Fin q :=
  (c (b.val + p*i), grid N hJ (b.val+p*i), ⟨i % q, Nat.mod_lt i hq⟩)

theorem cell_middle (hc : ∀ d, (c ⁻¹' {d}).OrdConnected) {i j m : ℕ}
    (hj : j < length N b) (he : cell (N:=N) b hJ hq c i = cell (N:=N) b hJ hq c j)
    (hi : i ≤ m) (hm : m ≤ j) (hr : m % q = i % q) :
    cell (N:=N) b hJ hq c m = cell (N:=N) b hJ hq c i := by
  have hn := lt_length.mp hj
  have h₁ := Nat.add_le_add_left (Nat.mul_le_mul_left p hi) b.val
  have h₂ := Nat.add_le_add_left (Nat.mul_le_mul_left p hm) b.val
  have ha : b.val+p*m < N := h₂.trans_lt hn
  have hb : b.val+p*i < N := h₁.trans_lt ha
  simp only [cell, Prod.mk.injEq] at he ⊢
  refine ⟨?_,Fin.ext ?_, Fin.ext hr⟩
  · exact (hc _).out (show b.val+p*i ∈ c ⁻¹' {c (b.val+p*i)} from rfl)
      (show b.val+p*j ∈ c ⁻¹' {c (b.val+p*i)} from he.1.symm) ⟨h₁,h₂⟩
  · have hh := congrArg Fin.val he.2.1
    rw [grid_val hJ hb, grid_val hJ hn] at hh
    rw [grid_val hJ ha, grid_val hJ hb]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right _ h₂)).trans_eq hh.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ h₁))

theorem cell_progression (hc : ∀ d, (c ⁻¹' {d}).OrdConnected)
    (hp : 0 < length N b) (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i < length N b, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ range (length N b), g i) :
    ∃ a M : ℕ, 0 < M ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧
      (∀ t < M, a+q*t < length N b ∧
        cell (N:=N) b hJ hq c (a+q*t) = cell (N:=N) b hJ hq c a) ∧
      δ/2 ≤ 𝔼 t ∈ range M, g (a+q*t) := by
  let e := cell (N:=N) b hJ hq c
  obtain ⟨k,hk,hu,hv⟩ := dense_fibre (nonempty_range_iff.mpr hp.ne') e g hδ
    (fun i hi => hg i (mem_range.mp hi)) havg
  let S := (range (length N b)).filter (fun i => e i = k)
  have hsame (i) (hi : i ∈ S) (j) (hj : j ∈ S) : e i = e j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hres (i) (hi : i ∈ S) (j) (hj : j ∈ S) : i % q = j % q :=
    congrArg (fun e : Fin Q × Fin J × Fin q => e.2.2.val) (hsame i hi j hj)
  have hmid (i) (hi : i ∈ S) (j) (hj : j ∈ S) (t) (h₁ : i ≤ t)
      (h₂ : t ≤ j) (h₃ : t % q = i % q) : t ∈ S := by
    have hj' := mem_range.mp (mem_filter.mp hj).1
    refine mem_filter.mpr ⟨mem_range.mpr (h₂.trans_lt hj'), ?_⟩
    exact (cell_middle b hJ hq c hc hj' (hsame i hi j hj) h₁ h₂ h₃).trans (mem_filter.mp hi).2
  obtain ⟨a,M,hM,he⟩ := progression_of_mid hk hq hres hmid
  have hs (t : ℕ) (ht : t < M) : a+q*t ∈ S :=
    by
      unfold S
      rw [he]
      exact mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩
  refine ⟨a,M,hM,?_,?_,?_⟩
  · rw [he, card_image_of_injective _ (ap_injective hq a)] at hu
    simp only [card_range, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hu
    convert hu using 1
    ring
  · intro t ht
    have ha : a ∈ S := by simpa using hs 0 hM
    exact ⟨mem_range.mp (mem_filter.mp (hs t ht)).1, hsame _ (hs t ht) _ ha⟩
  · rwa [he, expect_image (ap_injective hq a).injOn] at hv

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Freeze
/-! # A significant frozen discrepancy on a single long progression -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q p J : ℕ} {b : Fin p} {F : ℕ → X → ℂ}

theorem freeze (hp : p ≤ N) (hf : Allowed N Q dist F)
    (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ) (hJ : 0 < J) (hgrid : 8*(Q:ℝ) ≤ δ*J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (f : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧
      (∀ t < M, a + q*t < length N b) ∧
      LipschitzWith (Q:ℝ≥0) f ∧ (∀ y, ‖f y‖ ≤ 1) ∧
      δ/4 ≤ ‖𝔼 t ∈ range M, (f (h (a+q*t)) - avg A f (h (a+q*t)))‖ := by
  let n (i : ℕ) := b.val + p*i
  let g (i : ℕ) := (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re
  have h₁ (i : ℕ) (hi : i < length N b) : g i ≤ 2 := by
    have hb := hf.1 (n i) (lt_length.mp hi)
    have h₂ := (Complex.abs_re_le_norm _).trans (avg_norm A hb (h i))
    have h₃ := (Complex.re_le_norm _).trans (hb (h i))
    unfold g
    linarith only [(abs_le.mp h₂).1,h₃]
  have h₂ : δ ≤ 𝔼 i ∈ range (length N b), g i := by
    simp only [g,expect_sub_distrib]
    exact hc
  have hl := fun i hi => allowed_lip hf (n:=n i) (lt_length.mp hi)
  obtain ⟨hb,q,hq,hq',c,ht,he⟩ := hf
  obtain ⟨a,M,hM,hsize,hsub,ha⟩ :=
    cell_progression b hJ hq c ht (length_pos hp b) g hδ h₁ h₂
  let f := F (n a)
  have ha' : a < length N b := by simpa using (hsub 0 hM).1
  refine ⟨a,M,q,f,hM,hq,hq',hsize,fun t ht => (hsub t ht).1,hl a ha',
    hb (n a) (lt_length.mp ha'),?_⟩
  let v := fun t => f (h (a+q*t)) - avg A f (h (a+q*t))
  have hdiff (t : ℕ) (ht : t ∈ range M) : g (a+q*t) ≤ (v t).re + δ/4 := by
    let i := a + q*t
    obtain ⟨hi,hi'⟩ := hsub t (mem_range.mp ht)
    have hn := lt_length.mp hi
    have hn' := lt_length.mp ha'
    have hmod : n i % q = n a % q := by
      dsimp [n,i]
      rw [Nat.add_mod, Nat.mul_mod p, Nat.add_mul_mod_self_left, ← Nat.mul_mod, ← Nat.add_mod]
    have hclose (y : X) : ‖F (n i) y - f y‖ ≤ δ/8 := by
      have hx := he (n i) hn (n a) hn' (congrArg Prod.fst hi') hmod y y
      rw [dist_self, add_zero] at hx
      have hw := grid_width hJ hn hn' (congrArg (fun w => w.2.1) hi')
      refine hx.trans ((mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr hJ)]
      linarith
    have hclose' := avg_sub_le A (hl i hi).continuous (hl a ha').continuous
      (x := h i) (y := h i) (fun t => hclose (A.act t (h i)))
    have h₃ := (Complex.abs_re_le_norm _).trans hclose'
    have h₄ := (Complex.abs_re_le_norm _).trans (hclose (h i))
    simp only [Complex.sub_re] at h₃ h₄
    change (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re ≤
      (f (h i) - avg A f (h i)).re + δ/4
    rw [Complex.sub_re]
    unfold f at *
    linarith only [(abs_le.mp h₃).1, (abs_le.mp h₄).2]
  have hmean := ha.trans (expect_le_expect hdiff)
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hM.ne')] at hmean
  refine le_trans ?_ (Complex.re_le_norm (𝔼 t ∈ range M, v t))
  rw [Complex.re_expect]
  linarith

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Central
/-! # Isometric circle translation by an arbitrary rational central direction

The central vector may lie outside the top layer. Clearing the denominators
in its coordinates and multiplying by the lattice grid gives a usable
period, whether or not that period is primitive.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

namespace Central
open Module NilpotentLieBCHGroup Real
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (v : L)

def period := D.grid * arrayDenominator (D.basis.equivFun v)

theorem period_pos : 0 < period D v :=
  Nat.mul_pos D.grid_pos (arrayDenominator_pos _)

def direction : ℝ ⊗[ℚ] L :=
  rationalLieInclusion ((period D v : ℚ) • v)

theorem direction_eq :
    direction D v = (period D v : ℝ) • rationalLieInclusion v := by
  simp only [direction, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem direction_ne (hv : v ≠ 0) : direction D v ≠ 0 := by
  rw [direction_eq]
  refine smul_ne_zero (Nat.cast_ne_zero.mpr (period_pos D v).ne') ?_
  intro h
  exact hv (rationalLieInclusion_injective D.basis (h.trans (map_zero _).symm))

theorem direction_lattice : (⟨direction D v⟩ : D.RealGroup) ∈ D.realLattice := by
  refine Subgroup.mem_map.mpr ⟨⟨(period D v : ℚ) • v⟩,?_,rfl⟩
  have he : D.basis.equivFun ((period D v : ℚ) • v) ∈ scaledIntegerGrid D.grid := by
    refine ⟨clearedArray (D.basis.equivFun v),?_⟩
    rw [map_smul]
    ext i
    change (period D v : ℚ) * D.basis.equivFun v i =
      (D.grid : ℚ) * (clearedArray (D.basis.equivFun v) i : ℚ)
    rw [clearedArray_cast, period, Nat.cast_mul, mul_assoc]
  have h := D.inner_grid he
  change (⟨D.basis.equivFun.symm (D.basis.equivFun
    ((period D v : ℚ) • v))⟩ : D.filtration.Group) ∈ D.lattice at h
  rwa [LinearEquiv.symm_apply_apply] at h

theorem direction_central (hz : ∀ w : L, ⁅v,w⁆ = 0) (x : ℝ ⊗[ℚ] L) :
    ⁅direction D v, x⁆ = 0 := by
  rw [direction_eq, smul_lie, rationalLieInclusion_central v hz, smul_zero]

theorem period_bound {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    (period D v : ℝ) ≤ exp (p + d*p) := by
  rw [period, Nat.cast_mul, exp_add, Real.exp_nat_mul, arrayDenominator, Nat.cast_prod]
  refine mul_le_mul hD.2.1 ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _) (exp_nonneg _)
  calc
    _ ≤ ∏ _i : Fin d, exp p := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
      ((rationalLogHeight_le_iff _ _).mp (hv i)).2
    _ = _ := by simp

theorem norm_bound {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    coordinateL2Norm ((D.basis.baseChange ℝ).equivFun (direction D v)) ≤ exp (p^2+3*p) := by
  have hp := (Nat.cast_nonneg _).trans hD.1
  have ha (q : ℚ) (hq : rationalLogHeight q ≤ p) : |(q:ℝ)| ≤ exp p := by
    have hden : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
    have hnum : |(q.num:ℝ)| ≤ exp p := by
      simpa using ((rationalLogHeight_le_iff _ _).mp hq).1
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  refine (coordinateL2Norm_le_card_bound _
    (mul_nonneg (Nat.cast_nonneg (period D v)) (exp_nonneg p)) ?_).trans ?_
  · intro i
    change |(D.basis.baseChange ℝ).repr (direction D v) i| ≤ _
    rw [direction_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), rationalLieInclusion_coordinates]
    exact mul_le_mul_of_nonneg_left (ha _ (hv i)) (Nat.cast_nonneg _)
  · rw [Fintype.card_fin]
    have h₁ : (d:ℝ) + 1 ≤ exp p := (add_le_add hD.1 le_rfl).trans (Real.add_one_le_exp _)
    refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right (period_bound D v hD hv)
      (exp_nonneg _)) (by positivity) (exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hD.1 hp]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (hz : ∀ w : L, ⁅v,w⁆ = 0)

def action : let := D.metricSpace
    IsometricCircleAction D.Space := by
  let := D.metricSpace
  exact centralBCHCircleAction (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v)

theorem action_coe (r : ℝ) (x : D.Space) :
    let := D.metricSpace
    (action D v hz).act (r : Angle) x =
      realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (direction D v) r • x := by
  let := D.metricSpace
  exact centralBCHCircleAction_act_coe (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) r x

theorem displacement {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) (t : Angle) (x : D.Space) :
    let := D.metricSpace
    dist ((action D v hz).act t x) x ≤ exp (p^2 + 3*p) * ‖t‖ := by
  let := D.metricSpace
  exact (centralBCHCircleAction_displacement (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) t x).trans
    (mul_le_mul_of_nonneg_right (norm_bound D v hD hv) (norm_nonneg _))

theorem commutes (w : L) (hw : ∀ y : L, ⁅w,y⁆ = 0) :
    let := D.metricSpace
    (action D v hz).Commutes (action D w hw) := by
  let := D.metricSpace
  exact centralBCHCircleAction_commutes (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v) (direction D w)
    (direction_central D v hz) (direction_central D w hw)
    (direction_lattice D v) (direction_lattice D w)

end Central
end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Descent
/-! # Descending the invariant part through a rational central quotient -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

open Module NilpotentLieBCHGroup Real LocalSieve
open scoped TensorProduct

def quotientExponent (s : ℕ) : ℕ :=
  Classical.choose (exists_rationalReconstructionLipschitzBound_exp s)

theorem quotientExponent_two (s : ℕ) : 2 ≤ quotientExponent s :=
  (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).1

section

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (v : L)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) (I : LieIdeal ℚ L)
    (hI : I.toSubmodule = Submodule.span ℚ {v})

include hI in
theorem central_representative (z : D.RealGroup) (h : z.coord ∈ I.toSubmodule.baseChange ℝ) :
    let := D.metricSpace
    ∃ t : Angle, ∀ x, (Central.action D v hz).act t x = z • x := by
  let := D.metricSpace
  rw [hI, Submodule.baseChange_span, Set.image_singleton] at h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
  have hm : (Central.period D v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Central.period_pos D v).ne'
  refine ⟨((a / Central.period D v : ℝ) : Angle),?_⟩
  intro x
  rw [Central.action_coe]
  congr 1
  apply NilpotentLieBCHGroup.ext
  change (a / Central.period D v : ℝ) • Central.direction D v = z.coord
  rw [Central.direction_eq, smul_smul, div_mul_cancel₀ _ hm]
  exact ha

variable [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (E : RationalFilteredNilmanifold (L ⧸ I) s e)

abbrev lineMap := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
  (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))] in
theorem lineMap_surjective (y : E.Space) :
    ∃ x : D.RealGroup, QuotientGroup.mk (lineMap D I E x) = y := by
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ (lieQuotientMap_surjective I) y.coord
    exact ⟨⟨x⟩,congrArg QuotientGroup.mk (NilpotentLieBCHGroup.ext hx)⟩

variable {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hΓ : E.lattice ≤ D.lattice.map (mapOfSteps
      (hL:=D.filtration.lowerCentralSeries_eq_bot) (hM:=E.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap I)))
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p)

include hI hp hD hE hΓ he in
theorem descend_one {Q Q' : ℕ} (hQ : (Q:ℝ) ≤ exp p)
    (hQ' : exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (f : D.Space → ℂ)
    (hf : let := D.metricSpace; LipschitzWith (Q:ℝ≥0) f)
    (hb : ∀ y, ‖f y‖ ≤ 1) :
    let := D.metricSpace
    let := E.metricSpace
    ∃ g : E.Space → ℂ, LipschitzWith (Q':ℝ≥0) g ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ∀ x : D.RealGroup, g (QuotientGroup.mk (lineMap D I E x)) =
        avg (Central.action D v hz) f (QuotientGroup.mk x) := by
  let := D.metricSpace
  let := E.metricSpace
  let A := Central.action D v hz
  let H := ⌈exp p⌉₊
  have hker (k : D.RealGroup) (hk : k ∈ (lineMap D I E).ker) (x : D.RealGroup) :
      avg A f (QuotientGroup.mk (k * x)) = avg A f (QuotientGroup.mk x) := by
    have hm := (realification_mkQ_eq_zero_iff I.toSubmodule k.coord).mp
      (congrArg (fun z : E.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk))
    obtain ⟨t,ht⟩ := central_representative D v hz I hI k hm
    have hact := congrArg (avg A f) (ht (QuotientGroup.mk x))
    exact hact.symm.trans (avg_invariant A f t _)
  have hl : LipschitzWith (Q:ℝ≥0) (avg A f) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    refine avg_sub_le A hf.continuous hf.continuous fun t => ?_
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans_eq (by rw [(A.isometry_act t).dist_eq])
  have hu : ∀ y, ‖avg A f y‖ ≤ ((1:ℝ≥0):ℝ) := by simpa using avg_norm A hb
  let : MetricSpace (D.RealGroup ⧸ D.lattice.map realificationHom) := D.metricSpace
  let : MetricSpace (E.RealGroup ⧸ E.lattice.map realificationHom) := E.metricSpace
  obtain ⟨g,hg,hgl,hgu⟩ := exists_lipschitz_realification_reconstruction
    D.basis E.basis (lieQuotientMap I) (lieQuotientMap_surjective I) D.lattice E.lattice hΓ
    D.grid E.grid H D.grid_pos E.grid_pos (one_le_ceil_exp p) D.outer_grid E.outer_grid
    (fun i j => rationalHeightLE_ceil_exp (he i j))
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
    (avg A f) hker Q 1 hl hu
  refine ⟨g,hgl.weaken ?_,fun y => (hgu y).trans_eq NNReal.coe_one,hg⟩
  rw [Fintype.card_fin,Fintype.card_fin,← NNReal.coe_le_coe,NNReal.coe_natCast]
  refine le_trans ?_ hQ'
  exact (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).2
    d e H Q 1 (p+1) (by linarith) (hD.1.trans (by linarith))
    (hE.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    (by simpa using hQ.trans (exp_le_exp.mpr (show p ≤ p+1 by linarith)))
    (by simpa using Real.one_le_exp (show 0 ≤ p+1 by linarith))

include hI hp hD hE hΓ he in
theorem descend_allowed {N Q Q' : ℕ} (hQ : (Q:ℝ) ≤ exp p)
    (hQ' : exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (hqq : Q ≤ Q')
    (F : ℕ → D.Space → ℂ) (hf : let := D.metricSpace; Allowed N Q dist F) :
    let := D.metricSpace
    let := E.metricSpace
    ∃ G : ℕ → E.Space → ℂ, Allowed N Q' dist G ∧ ∀ n < N, ∀ x : D.RealGroup,
      G n (QuotientGroup.mk (lineMap D I E x)) =
        family (Central.action D v hz) F n (QuotientGroup.mk x) := by
  classical
  let := D.metricSpace
  let := E.metricSpace
  have h₀ (n : ℕ) (hn : n < N) := descend_one D v hz I hI E hp hD hE hΓ he hQ hQ'
    (F n) (allowed_lip hf hn) (hf.1 n hn)
  choose! G hl hu hg using h₀
  refine ⟨G,?_,hg⟩
  have ha := LocalLift.enlarge (allowed (Central.action D v hz) hf)
    (fun _ _ => dist_nonneg) hqq
  obtain ⟨_,q,hq,hq',c,hc,h⟩ := ha
  refine ⟨hu,q,hq,hq',c,hc,?_⟩
  intro n hn m hm he₁ he₂ x y
  have ht : ‖G n x - G m x‖ ≤ Q' * |(n:ℝ)/N-(m:ℝ)/N| := by
    obtain ⟨z,rfl⟩ := lineMap_surjective D I E x
    rw [hg n hn,hg m hm]
    have hr := h n hn m hm he₁ he₂ (QuotientGroup.mk z) (QuotientGroup.mk z)
    rw [dist_self,add_zero] at hr
    exact hr
  have hs := (hl m hm).dist_le_mul x y
  rw [dist_eq_norm, NNReal.coe_natCast] at hs
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub (G n x) (G m x) (G m y)).trans
    (add_le_add ht hs)

end
end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Twist
/-! # A half-turn in a nonzero central mode -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem half_turn {k : ℤ} (hk : k ≠ 0) :
    character (k • ((1 / 2 / (k : ℝ) : ℝ) : Angle)) = -1 := by
  have h := fourier_add_half_inv_index hk (by norm_num : (0:ℝ) < 1) (0 : Angle)
  simpa [fourier_apply,character] using h

theorem exists_twist {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (v : L)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) {k : ℤ} (hk : k ≠ 0) (f : D.Space → ℂ)
    (hf : let := D.metricSpace
      ∀ t x, f ((Central.action D v hz).act t x) = character (k • t) * f x) :
    ∃ z : D.RealGroup, z.coord ∈ (LieAlgebra.center ℚ L).toSubmodule.baseChange ℝ ∧
      (∀ x, Commute z x) ∧ ∀ x, f (z • x) = (-1:ℂ) * f x := by
  let := D.metricSpace
  let r := 1 / 2 / (k : ℝ)
  refine ⟨realBCHLine (Central.direction D v) r, ?_,
    realBCHLine_commute _ (Central.direction_central D v hz) _, ?_⟩
  · have hv : v ∈ (LieAlgebra.center ℚ L).toSubmodule := by
      intro y
      rw [← lie_skew,hz,neg_zero]
    change r • ((1:ℝ) ⊗ₜ[ℚ] ((Central.period D v:ℚ) • v)) ∈ _
    exact Submodule.smul_mem _ r
      (Submodule.tmul_mem_baseChange_of_mem 1
        (Submodule.smul_mem _ (Central.period D v:ℚ) hv))
  · intro x
    have h := hf (r : Angle) x
    rw [Central.action_coe,show character (k • (r : Angle)) = -1 from half_turn hk] at h
    exact h

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Circle
/-! # The nonconstant part of a central circle average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

open MeasureTheory

variable {X Ω : Type*} [PseudoMetricSpace X] {m : ℕ}

def cap (O δ : ℝ) := (O + 1)^3 / δ^3 + 2

theorem cap_pos {O δ : ℝ} (ho : 0 ≤ O) (hδ : 0 < δ) :
    0 < cap O δ := by unfold cap; positivity

theorem zero_mem (hm : 0 < m) : (0:ℤ) ∈ fejerFrequencies m :=
  mem_image.mpr ⟨(⟨0,hm⟩,⟨0,hm⟩),mem_univ _,sub_self _⟩

theorem zero_coefficient (hm : 0 < m) : fejerCoefficient m 0 = 1 := by
  have hd : univ.filter (fun t : Fin m × Fin m => fejerPairFrequency t = 0) =
      (univ : Finset (Fin m)).diag := by
    ext ⟨i,j⟩
    simp [fejerPairFrequency, sub_eq_zero, Fin.ext_iff]
  rw [fejerCoefficient, hd, diag_card, card_univ, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.mpr hm.ne')]

variable (A : IsometricCircleAction X)

theorem zero_component (hm : 0 < m) (f : X → ℂ) (x : X) :
    A.component m 0 f x = avg A f x := by
  let := A.toAddAction
  change (fejerCoefficient m 0 : ℂ) *
    (∫ t : Angle, character ((-(-0:ℤ)) • t) * f (A.act t x) ∂circleHaar) = _
  simp only [zero_coefficient hm, Complex.ofReal_one, neg_zero, zero_smul,
    character_zero, one_mul, avg]

theorem sum_nonzero (hm : 0 < m) (f : X → ℂ) (x : X) :
    ∑ j : (fejerFrequencies m).erase 0, A.component m j.val f x =
      A.smooth m f x - avg A f x := by
  rw [sum_coe_sort _ (fun j => A.component m j f x), eq_sub_iff_add_eq,
    ← zero_component A hm, sum_erase_add _ _ (zero_mem hm), A.smooth_eq_sum]

/-- The nonconstant Fejér terms have a large component whenever
subtracting the central mean changes a finite average significantly. -/
theorem circle_frequency {D L : ℝ≥0} (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {S : Finset Ω} (hs : S.Nonempty) (x : Ω → X) {f : X → ℂ}
    (hf : LipschitzWith L f) (hb : ∀ y, ‖f y‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hc : δ ≤ ‖𝔼 i ∈ S, (f (x i) - avg A f (x i))‖) :
    ∃ (k : ℤ) (v : X → ℂ), k ≠ 0 ∧ |(k:ℝ)| ≤ cap (L * (D:ℝ)) (δ/2) ∧
      LipschitzWith L v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      δ / (2 * (cap (L * (D:ℝ)) (δ/2))^2) ≤ ‖𝔼 i ∈ S, v (x i)‖ := by
  let O := (L:ℝ) * D
  have hO : 0 ≤ O := by unfold O; positivity
  have hδ' : 0 < δ/2 := by positivity
  obtain ⟨m,hm,hcut,hmax⟩ := exists_fejer_cutoff hO hδ'
  let J := (fejerFrequencies m).erase 0
  have hcard : (Fintype.card ↥J : ℝ) ≤ (cap O (δ/2))^2 := by
    rw [Fintype.card_coe]
    have h₁ : J.card ≤ m^2 := (card_erase_le ..).trans (card_fejerFrequencies_le m)
    refine (Nat.cast_le.mpr h₁).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmax 2
  have he (y : X) : ‖A.smooth m f y - f y‖ ≤ δ/2 := by
    refine (A.smooth_error hm hf.continuous hO
      (show 0 < (δ/2) / (2 * (O+1)) by positivity) ?_ y).trans
        (fejer_error_le_of_cutoff hO hδ' hm hcut)
    intro t z
    rw [← dist_eq_norm, show O * ‖t‖ = (L:ℝ) * (D * ‖t‖) from mul_assoc ..]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd t z) L.coe_nonneg)
  have herr (i : Ω) (_hi : i ∈ S) :
      ‖(∑ j : J, A.component m j.val f (x i)) - (f (x i) - avg A f (x i))‖ ≤ δ/2 := by
    rw [sum_nonzero A hm, sub_sub_sub_cancel_right]
    exact he _
  obtain ⟨j,hj⟩ := biased_summand hs _ (fun j : J => fun i => A.component m j.val f (x i))
    hδ (pow_pos (cap_pos hO hδ') 2) hcard herr hc
  have hmem := mem_erase.mp j.property
  have hfreq : |(j.val:ℝ)| < m := by exact_mod_cast abs_lt_of_mem_fejerFrequencies hmem.2
  refine ⟨-j.val,A.component m j.val f, neg_ne_zero.mpr hmem.1, ?_,
    A.component_lipschitz hm _ hf, ?_, A.component_character _ _ _,hj⟩
  · rw [Int.cast_neg, abs_neg]
    exact hfreq.le.trans hmax
  · simpa using A.component_norm_le hm j.val (f:=f) (B:=1) (by simpa using hb)

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Extract
/-! # A vertical character from a local discrepancy -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]

/-- A local discrepancy supplies a single, genuine character on a long
progression inside the original line, at explicit polynomial cost. -/
theorem extract (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p J : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ)
    (hJ : 0 < J) (hgrid : 8*(Q:ℝ) ≤ δ*J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧ (∀ t < M, a + q*t < length N b) ∧
      k ≠ 0 ∧ |(k:ℝ)| ≤ cap (Q * (D:ℝ)) (δ/4/2) ∧
      LipschitzWith (Q:ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      (δ/4) / (2 * (cap (Q * (D:ℝ)) (δ/4/2))^2) ≤
        ‖𝔼 t ∈ range M, v (h (a+q*t))‖ := by
  obtain ⟨a,M,q,f,hM,hq,hq',hsize,hline,hl,hb,hfrozen⟩ := freeze A hp hf h hδ hJ hgrid hc
  obtain ⟨k,v,hk,hcap,hv,hunit,hchar,hbias⟩ :=
    circle_frequency A hd (nonempty_range_iff.mpr hM.ne') (fun i => h (a+q*i)) hl hb
      (div_pos hδ (by norm_num : (0:ℝ)<4)) hfrozen
  rw [NNReal.coe_natCast] at hcap hbias
  exact ⟨a,M,q,k,v,hM,hq,hq',hsize,hline,hk,hcap,hv,hunit,hchar,hbias⟩

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Torus
/-! # A polynomial-size Fejér expansion on a fixed-dimensional central torus

The frequencies and the indexing set work simultaneously for all
observables with the prescribed bounds. Each summand inherits every
equivariance commuting with the torus action.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

def height (d : ℕ) (O δ : ℝ) := cap O (δ / (d+1))

theorem height_pos (d : ℕ) {O δ : ℝ} (h : 0 ≤ O) (hδ : 0 < δ) :
    0 < height d O δ := cap_pos h (by positivity)

/-- The frequency bound is cubic in the Lipschitz constant, the orbit
speed, and the inverse tolerance. The number of summands is at most
the frequency bound raised to twice the torus dimension. -/
theorem torus (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (inst : Fintype J), let := inst
      ∃ (ν : J → ι → ℤ) (V : J → (X → ℂ) → X → ℂ),
        (Fintype.card J : ℝ) ≤
          (height (Fintype.card ι) (L * (D:ℝ)) δ)^(2 * Fintype.card ι) ∧
        (∀ j i, |(ν j i : ℝ)| ≤ height (Fintype.card ι) (L * (D:ℝ)) δ) ∧
        ∀ f : X → ℂ, LipschitzWith L f → (∀ y, ‖f y‖ ≤ 1) →
          (∀ j, LipschitzWith L (V j f) ∧ ∀ y, ‖V j f y‖ ≤ 1) ∧
          (∀ j i (t : Angle) y, V j f ((A i).act t y) = character (ν j i • t) * V j f y) ∧
          (∀ (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
            (∀ y, f (g y) = z * f y) → ∀ j y, V j f (g y) = z * V j f y) ∧
          ∀ y, ‖(∑ j, V j f y) - f y‖ ≤ δ := by
  classical
  let s := (univ : Finset ι).toList
  have hs : s.length = Fintype.card ι := by simp [s]
  have hi (i : ι) : ∃ t : Fin s.length, s.get t = i :=
    List.mem_iff_get.mp (by simp [s])
  choose u hu using hi
  let O := (L:ℝ)*D
  have hO : 0 ≤ O := mul_nonneg L.coe_nonneg D.coe_nonneg
  let ε := δ / (s.length + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN,hcut,hcap⟩ := exists_fejer_cutoff hO hε
  have hmax : (N:ℝ) ≤ height (Fintype.card ι) O δ := by rw [←hs]; exact hcap
  let J := Fin s.length → FejerChoice N
  let ν (j : J) (i : ι) := -(j (u i) : ℤ)
  let V (j : J) := iteratedCircleComponent N A s (fun r => (j r : ℤ))
  refine ⟨J,inferInstance,ν,V,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_fejerChoices N s.length)).trans ?_
    rw [Nat.cast_pow,hs]
    exact pow_le_pow_left₀ (Nat.cast_nonneg N) hmax _
  · intro j i
    have h : |(j (u i) : ℤ)| < (N:ℤ) := abs_lt_of_mem_fejerFrequencies (j (u i)).property
    simp only [ν, Int.cast_neg, abs_neg]
    exact (show |((j (u i) : ℤ):ℝ)| ≤ N by exact_mod_cast h.le).trans hmax
  · intro f hf hb
    refine ⟨?_,?_,?_,?_⟩
    · intro j
      refine ⟨iteratedCircleComponent_lipschitz hN A s _ hf, ?_⟩
      have h := iteratedCircleComponent_norm_le hN A s (fun r => (j r : ℤ)) (B:=1)
        (f:=f) (by simpa using hb)
      simpa only [NNReal.coe_one] using h
    · intro j i t x
      have h := iteratedCircleComponent_character N A s (fun r => (j r : ℤ))
        (fun i _ j _ => hc i j) f (u i) t x
      rw [hu i] at h
      exact h
    · intro g z hg hz j
      exact iteratedCircleComponent_equivariant N A s _ g z (fun i _ => hg i) hz
    · intro y
      have hη : 0 < ε / (2*(O+1)) := by positivity
      unfold V
      rw [← iteratedCircleSmooth_eq_sum hN A s hf y]
      refine (iteratedCircleSmooth_orbit_error hN A s hf hη
        (fun i _ => hd i) y).trans ?_
      refine (mul_le_mul_of_nonneg_left (fejer_error_le_of_cutoff hO hε hN hcut)
        (Nat.cast_nonneg _)).trans ?_
      unfold ε
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.ExtractExp
/-! # Explicit costs for the local circle extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

namespace Budget

variable {x y : ℝ}

theorem mesh {Q : ℕ} (hx : 3 ≤ x) (hQ : (Q:ℝ) ≤ x) :
    ∃ J : ℕ, 0 < J ∧ 8*(Q:ℝ) ≤ x⁻¹*J ∧ (J:ℝ) ≤ x^4 := by
  have hp : 0 < x := by linarith
  let J := ⌈8*x^2⌉₊
  have hJ : 8*x^2 ≤ (J:ℝ) := Nat.le_ceil _
  refine ⟨J, Nat.cast_pos.mp ((show 0 < 8*x^2 by positivity).trans_le hJ), ?_, ?_⟩
  · rw [← div_eq_inv_mul, le_div_iff₀ hp]
    apply le_trans _ hJ
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hp.le
  · have h₂ : 9 ≤ x^2 := by nlinarith
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*x^2)).le.trans ?_
    nlinarith only [h₂,mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]

theorem cutoff (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x^2) :
    cap y (x⁻¹/4/2) ≤ x^19 := by
  have hp : 0 < x := by linarith
  have h₂ : 9 ≤ x^2 := by nlinarith
  have h₁ : y + 1 ≤ x^3 := by
    nlinarith only [h,h₂,mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h₃ : (x⁻¹/4/2)⁻¹ ≤ x^3 := by
    rw [inv_div, div_div_eq_mul_div, div_inv_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hp.le,hp]
  rw [cap, div_eq_mul_inv, ← inv_pow]
  refine (add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (pow_le_pow_left₀ (by positivity) h₃ 3) (by positivity) (by positivity)) le_rfl).trans ?_
  have h₄ := pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 0 ≤ 18 by decide)
  rw [pow_zero] at h₄
  nlinarith only [h₄,mul_le_mul_of_nonneg_right hx (pow_nonneg hp.le 18)]

theorem bias (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x^2) :
    (x^41)⁻¹ ≤ (x⁻¹/4)/(2 * (cap y (x⁻¹/4/2))^2) := by
  have hp : 0 < x := by linarith
  have hc := cap_pos hy (by positivity : 0 < x⁻¹/4/2)
  have h₂ : 8 ≤ x^2 := by nlinarith
  rw [div_div]
  have ht : 4 * (2*(cap y (x⁻¹/4/2))^2) ≤ x^40 := calc
    _ = 8 * (cap y (x⁻¹/4/2))^2 := by ring
    _ ≤ x^2 * (x^19)^2 :=
      mul_le_mul h₂ (pow_le_pow_left₀ hc.le (cutoff hx hy h) _) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  refine le_trans ?_ (div_le_div_of_nonneg_left (inv_nonneg.mpr hp.le) (by positivity) ht)
  exact le_of_eq (by field_simp)

theorem length_cost (hx : 3 ≤ x) {Q J q M H T : ℕ} (hQ : (Q:ℝ) ≤ x)
    (hJ : (J:ℝ) ≤ x^4) (hq : q ≤ Q) (hH : H ≤ T)
    (hs : x⁻¹*T ≤ 4 * (Q:ℝ) * J * q * M) :
    (x^41)⁻¹ * H ≤ M := by
  have hp : 0 < x := by linarith
  have h₂ : 4 ≤ x^2 := by nlinarith
  have ht : 4 * (Q:ℝ) * J * q ≤ x^40 := calc
    _ ≤ x^2 * x * x^4 * x :=
      mul_le_mul (mul_le_mul (mul_le_mul h₂ hQ (by positivity) (sq_nonneg _))
        hJ (by positivity) (by positivity)) ((Nat.cast_le.mpr hq).trans hQ)
          (by positivity) (by positivity)
    _ = x^8 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hm := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (inv_nonneg.mpr hp.le)).trans
    (hs.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  rw [← div_eq_inv_mul, div_le_iff₀ hp] at hm
  exact hm.trans_eq (by ring)

end Budget

open LocalSieve Minimax LocalLift Real

variable {X : Type*} [PseudoMetricSpace X]

/-- All three losses are bounded by a factor of exp(41 r), including
the length lost at the freezing step. -/
theorem extract_exp (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) (H : ℕ) (hH : H ≤ length N b)
    {r : ℝ} (hr : 2 ≤ r) (hQ : (Q:ℝ) ≤ exp r) (hD : (D:ℝ) ≤ exp r)
    (hc : exp (-r) ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      exp (-(41*r)) * H ≤ M ∧ (∀ t < M, a + q*t < length N b) ∧
      k ≠ 0 ∧ |(k:ℝ)| ≤ exp (41*r) ∧
      LipschitzWith (Q:ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      exp (-(41*r)) ≤ ‖𝔼 t ∈ range M, v (h (a+q*t))‖ := by
  have hx : 3 ≤ exp r := by linarith only [hr,Real.add_one_le_exp r]
  have hy := mul_nonneg (Nat.cast_nonneg Q) D.coe_nonneg
  have hprod : (Q:ℝ)*D ≤ (exp r)^2 := (mul_le_mul hQ hD D.coe_nonneg
    (exp_nonneg r)).trans_eq (sq _).symm
  obtain ⟨J,hJ,hgrid,hJ'⟩ := Budget.mesh hx hQ
  rw [exp_neg] at hc
  obtain ⟨a,M,q,k,v,hM,hq,hq',hs,hi,hk,hw,hl,hu,hv,hb⟩ :=
    extract A hd hp hf h (inv_pos.mpr (exp_pos r)) hJ hgrid hc
  have he : exp (41*r) = (exp r)^41 := by simpa using Real.exp_nat_mul r 41
  rw [exp_neg,he]
  exact ⟨a,M,q,k,v,hM,hq,hq',Budget.length_cost hx hQ hJ' hq' hH hs,hi,hk,
    hw.trans ((Budget.cutoff hx hy hprod).trans (pow_le_pow_right₀ (by linarith) (by decide))),
    hl,hu,hv,(Budget.bias hx hy hprod).trans hb⟩

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.WeightedTorus
/-! # Common torus frequency on weighted subintervals -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

variable {X ι Ω V J : Type*} [Fintype J]

/-- Uniform approximation of a test only costs its error times the
total mass. Individual weights may be arbitrarily large. -/
theorem weighted_component (S : Finset Ω) (w u : Ω → ℂ) (v : J → Ω → ℂ)
    {δ B M : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hM : 0 < M)
    (hm : (Fintype.card J : ℝ) ≤ M) (hw : ∑ i ∈ S, ‖w i‖ ≤ B)
    (he : ∀ i ∈ S, ‖(∑ j, v j i) - u i‖ ≤ δ/2)
    (hc : δ*B ≤ ‖∑ i ∈ S, w i * u i‖) :
    ∃ j, δ*B/(2*M) ≤ ‖∑ i ∈ S, w i * v j i‖ := by
  let r := fun j => ∑ i ∈ S, w i * v j i
  have he' : ‖(∑ j, r j) - ∑ i ∈ S, w i * u i‖ ≤ B * (δ/2) := by
    unfold r
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ δ/2))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
  have hr : δ*B/2 ≤ ∑ j, ‖r j‖ := by
    have h := norm_le_norm_add_norm_sub (∑ j, r j) (∑ i ∈ S, w i * u i)
    linarith only [h,hc,he',norm_sum_le univ r]
  have hn : (univ : Finset J).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hr
    exact (not_lt_of_ge hr) (by positivity)
  have hsmall : (∑ _j : J, δ*B/(2*M)) ≤ δ*B/2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ δ*B/(2*M))).trans_eq ?_
    field_simp
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le hn (hsmall.trans hr)
  exact ⟨j,hj⟩

theorem large_colour [Fintype V] [Nonempty V] (c : V → J) {M : ℝ}
    (hm : (Fintype.card J:ℝ) ≤ M) :
    ∃ (j : J) (W : Finset V), W.Nonempty ∧ (Fintype.card V:ℝ) ≤ M * W.card ∧
      ∀ t ∈ W, c t = j := by
  classical
  have hJ : Nonempty J := Nonempty.map c inferInstance
  let w := fun j => univ.filter (fun t => c t = j)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => (w j).card) univ_nonempty
  have hs : Fintype.card V ≤ Fintype.card J * (w j).card := calc
    Fintype.card V = ∑ t : V, (1:ℕ) := by simp
    _ = ∑ i : J, ∑ _ ∈ w i, (1:ℕ) :=
      (sum_fiberwise_of_maps_to (fun v _ => mem_univ (c v)) _).symm
    _ ≤ ∑ _i : J, (w j).card := sum_le_sum fun i hi => by simpa using hj i hi
    _ = _ := by simp
  have hn : (w j).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero] at hs
    exact Fintype.card_pos.not_ge hs
  refine ⟨j,w j,hn,?_,fun t ht => (mem_filter.mp ht).2⟩
  have hreal : (Fintype.card V:ℝ) ≤ (Fintype.card J:ℝ) * (w j).card := by exact_mod_cast hs
  exact hreal.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

variable [Fintype ι] [PseudoMetricSpace X] [Fintype V] [Nonempty V]

def count (d : ℕ) (O δ : ℝ) := (height d O (δ/2))^(2*d)

/-- Each vertex can carry its own weighted interval, orbit and
observable. Both extraction costs are explicit, independent of the
number of vertices and of the number of points on an interval. -/
theorem common_frequency (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (B : V → ℝ) (hB : ∀ v, 0 < B v)
    (S : V → Finset Ω) (w : V → Ω → ℂ) (x : V → Ω → X)
    (F : V → X → ℂ) (hl : ∀ v, LipschitzWith L (F v)) (hb : ∀ v y, ‖F v y‖ ≤ 1)
    (hw : ∀ v, ∑ i ∈ S v, ‖w v i‖ ≤ B v)
    (hu : ∀ v, δ*B v ≤ ‖∑ i ∈ S v, w v i * F v (x v i)‖) :
    ∃ (ν : ι → ℤ) (W : Finset V) (G : V → X → ℂ),
      W.Nonempty ∧ (Fintype.card V:ℝ) ≤ count (Fintype.card ι) (L * (D:ℝ)) δ * W.card ∧
      (∀ i, |(ν i : ℝ)| ≤ height (Fintype.card ι) (L * (D:ℝ)) (δ/2)) ∧
      (∀ v, LipschitzWith L (G v) ∧ ∀ y, ‖G v y‖ ≤ 1) ∧
      (∀ v i (t : Angle) y, G v ((A i).act t y) = character (ν i • t) * G v y) ∧
      (∀ v (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
        (∀ y, F v (g y) = z * F v y) → ∀ y, G v (g y) = z * G v y) ∧
      ∀ v ∈ W, δ*B v/(2*count (Fintype.card ι) (L * (D:ℝ)) δ) ≤
        ‖∑ i ∈ S v, w v i * G v (x v i)‖ := by
  obtain ⟨J,inst,ν,U,hcard,hfreq,hU⟩ := torus A hc hd L (show 0 < δ/2 by positivity)
  let R := count (Fintype.card ι) (L * (D:ℝ)) δ
  have hR : 0 < R := pow_pos (height_pos _ (mul_nonneg L.coe_nonneg D.coe_nonneg)
    (by positivity : 0 < δ/2)) _
  have hgood (v : V) := hU (F v) (hl v) (hb v)
  have pick (v : V) : ∃ j : J, δ*B v/(2*R) ≤
      ‖∑ i ∈ S v, w v i * U j (F v) (x v i)‖ :=
    weighted_component (S v) (w v) (fun i => F v (x v i))
      (fun j i => U j (F v) (x v i)) hδ (hB v) hR hcard (hw v)
      (fun i _ => (hgood v).2.2.2 (x v i)) (hu v)
  choose c hchoose using pick
  obtain ⟨j,W,hn,hm,hconst⟩ := large_colour c hcard
  exact ⟨ν j, W, fun v => U j (F v), hn,hm,hfreq j,fun v => (hgood v).1 j,
    fun v => (hgood v).2.1 j, fun v g z hg hz => (hgood v).2.2.1 g z hg hz j,
    fun v hv => hconst v hv ▸ hchoose v⟩

end ArrayChowla.Vertical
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

namespace ArrayChowla.LocalLift.Problem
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

end ArrayChowla.LocalLift.Problem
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

namespace ArrayChowla.Minimax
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

end ArrayChowla.Minimax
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

namespace ArrayChowla.Minimax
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

end ArrayChowla.Minimax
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

namespace ArrayChowla.Minimax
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

end ArrayChowla.Minimax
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

namespace ArrayChowla.Minimax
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

end ArrayChowla.Minimax
end
end
