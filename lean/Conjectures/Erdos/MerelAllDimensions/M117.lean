import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M116

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.WittVanishing.OneDenominator.Rounds
section
open MvPolynomial WittJet NumberField Finset GradedAlgebra FiltrationCone
open scoped Pointwise
noncomputable section
namespace WittVanishing.PolynomialSystem
variable {F ι : Type} [Field F] [NumberField F] {n s k : ℕ} {D : PolynomialSystem F ι n s k}
  [Fintype ι] [DecidableEq ι] {R : Subring (𝓞 F)} {S : ScaledSolution D R} {i : ℕ}
namespace SolutionWithDuality
open SolutionAtPrime
variable (Y : SolutionWithDuality S)
theorem two_mul_graphOrder_le (i : ℕ) : 2 * Y.graphOrder ≤ (roundExponent D i * unit Y) := by
  grw [← le_roundExponent, graphOrder, mul_assoc]
abbrev powerIdeal (i : ℕ) := (.span {Y.clearingFactor} * (clearedIdeal (toSolutionAtPrime Y)) i) ^ (roundExponent D i * unit Y)
theorem powerIdeal_le {J} (le : ∀ z ∈ (powerIdeal Y) i, z ∈ (forms (toSolutionAtPrime Y)) ((roundExponent D i * unit Y) • (11 * (formDegree D))) → z ∈ J) : (powerIdeal Y) i ≤ J := by
  rw [powerIdeal, clearedIdeal_eq_span, Ideal.span_mul_span, Ideal.span, Submodule.span_pow] at le ⊢
  refine Ideal.span_le.2 fun z hz ↦
    le z (Ideal.subset_span hz) (Submodule.pow_subset_graded (forms (toSolutionAtPrime Y)) ?_ _ hz)
  rintro _ ⟨_, rfl, f, hf, rfl⟩
  exact Y.clearingFactor_mul_mem hf.1
theorem powerIdeal_zero_le : (powerIdeal Y) 0 ≤ (graphIdeal Y) true 0 ⊔ (graphIdeal Y) false 0 := by
  let gens (b) := {f ∈ (forms (toSolutionAtPrime Y)) (formDegree D) | f ∈ Y.orderAlongGraph b 0 1}
  have power (b) : .span (gens b) ^ Y.graphOrder ≤ (graphIdeal Y) b 0 :=
    span_pow_le_coreIdeal (Y.mem_orderAlongGraph_zero b) (fun _ ↦ And.left) (fun _ ↦ And.right) _
  have start := calc (clearedIdeal (toSolutionAtPrime Y)) 0
    _ ≤ ⨆ b, .span (gens b) := Ideal.span_le.2 fun _ ⟨form, b, order⟩ ↦
        Ideal.mem_iSup_of_mem b (Ideal.subset_span ⟨form, order⟩)
    _ = .span (gens true) ⊔ .span (gens false) := iSup_bool_eq
  calc (powerIdeal Y) 0 ≤ (.span (gens true) ⊔ .span (gens false)) ^ (Y.graphOrder + Y.graphOrder) := by
        grw [powerIdeal, Ideal.mul_le_right, start, roundExponent,
          pow_zero, one_mul, two_mul, add_mul, graphOrder]
    _ ≤ _ := by grw [Ideal.sup_pow_add_le_pow_sup_pow, power, power]
variable {Y} (hi : i < s)
include hi
theorem mul_mem_liouvilleIdeal_sup {I w y} {a G : ℕ} {c : ℝ}
    (hw : w ∈ .span {(numeratorForm (toSolutionAtPrime Y)) ^ G} ⊓ (.span {(multiplierForm (toSolutionAtPrime Y)) ^ a} ⊔ I))
    (low : (topDegree Y) - c ≤ (formDegree D) * (G + a - 2 * Y.graphOrder)) (hy : y ∈ (forms (toSolutionAtPrime Y)) c) :
    y * w ∈ Y.liouvilleIdeal I i G ⊔ (graphIdeal Y) false (i + 1) := by
  set r := Y.graphOrder
  obtain ⟨y₁, ⟨form₁, pole⟩, y₂, ⟨form₂, order⟩, rfl⟩ :=
    Submodule.mem_sup.1 (Y.forms_le_poleLE_sup false hi r hy)
  have error : y₂ ∈ (graphIdeal Y) false (i + 1) :=
    mem_coreIdeal_of_mem (Y.mem_orderAlongGraph_zero _) form₂ order
  have free : (multiplierForm (toSolutionAtPrime Y)) ^ a ∈ Y.poleLE i 0 := by
    simpa using SetLike.pow_mem_graded a Y.multiplierForm_mem_poleLE
  have form : y₁ * (multiplierForm (toSolutionAtPrime Y)) ^ a ∈ (forms (toSolutionAtPrime Y)) (c + a • (formDegree D)) :=
    SetLike.mul_mem_graded form₁ (SetLike.pow_mem_graded _ Y.multiplierForm_mem)
  have pole_le : ((topDegree Y) - (c + a • (formDegree D))) / (formDegree D) + (r + 0) ≤ G - r := by
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity [D.k_pos]), nsmul_eq_mul]
    linarith
  have light : y₁ * (multiplierForm (toSolutionAtPrime Y)) ^ a ∈ coreIdeal (forms (toSolutionAtPrime Y)) (topDegree Y) (Y.poleLE i (G - r)) :=
    mem_coreIdeal form fun g hg ↦ weightLE_mono pole_le <|
      SetLike.mul_mem_graded (Y.forms_le_poleLE hg) (SetLike.mul_mem_graded pole free)
  have main : y₁ * w ∈ Y.liouvilleIdeal I i G := by
    refine ⟨?_, Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hw.1)⟩
    obtain ⟨g, x, hx, rfl⟩ : ∃ g, ∃ x ∈ I, g * (multiplierForm (toSolutionAtPrime Y)) ^ a + x = w := Ideal.mem_span_singleton_sup.1 hw.2
    rw [mul_add y₁, mul_left_comm, add_comm]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ light)
  rw [add_mul]
  exact Submodule.add_mem_sup main (Ideal.mul_mem_right _ _ error)
open Ideal in
theorem exists_eq_of_mem_powerIdeal_succ {z} (mem : z ∈ (powerIdeal Y) (i + 1)) :
    ∃ w ∈ span {(numeratorForm (toSolutionAtPrime Y)) ^ (6 * ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y)))} ⊓ (span {(multiplierForm (toSolutionAtPrime Y)) ^ ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y))} ⊔ (powerIdeal Y) i), ∃ x ∈ (powerIdeal Y) i,
      z = ((toJetRing (toSolutionAtPrime Y) (X none)) * (denominatorForm (toSolutionAtPrime Y)) ^ 4) ^ (20 * (formDegree D) * (roundExponent D i * unit Y)) * w + x := by
  let m := (roundExponent D i * unit Y)
  let η := Y.clearingFactor
  let I := span {η} * (clearedIdeal (toSolutionAtPrime Y)) (i + 1)
  have exponent : (roundExponent D (i + 1) * unit Y) = m + ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y)) := by
    rw [roundExponent_succ]
    ring
  have split := calc (powerIdeal Y) (i + 1)
    _ = I ^ m * I ^ ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y)) := by rw [powerIdeal, exponent, pow_add]
    _ ≤ span {η ^ m} * I ^ ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y)) := by grw [pow_right_mono mul_le_left m, span_singleton_pow]
  obtain ⟨g, hg, rfl⟩ := mem_span_singleton_mul.1 (split mem)
  have unit_le : Y.unit ≤ m :=
    Nat.le_mul_of_pos_left _ ((D.le_roundExponent i).trans_lt' (by positivity [D.k_pos]))
  let W := Y.dependenceIdeal i
  have large : W.integralClosure ^ ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y)) ≤ W ^ (m + (20 * (formDegree D) * (roundExponent D i * unit Y))) :=
    (pow_le_pow_right (by lia)).trans (Y.integralClosure_pow_le i hi _)
  obtain ⟨w, hw, x, hx, rfl⟩ := Y.exists_eq_pow_mul_add_of_mem_pow (by lia) large hg
  have old : span {η ^ m} * (clearedIdeal (toSolutionAtPrime Y)) i ^ m = (powerIdeal Y) i := by rw [← span_singleton_pow, ← mul_pow]
  have new : span {η ^ m} * (span {(multiplierForm (toSolutionAtPrime Y)) ^ ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y))} ⊔ (clearedIdeal (toSolutionAtPrime Y)) i ^ m) ≤ span {(multiplierForm (toSolutionAtPrime Y)) ^ ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y))} ⊔ (powerIdeal Y) i := by
    grw [Ideal.mul_sup, old, mul_le_right]
  have η_mem := mem_span_singleton_self (η ^ m)
  exact ⟨η ^ m * w, ⟨mul_mem_left _ _ hw.1, new (mul_mem_mul η_mem hw.2)⟩,
    η ^ m * x, old.le (mul_mem_mul η_mem hx), by ring⟩
theorem powerIdeal_succ_le_coreIdeal : (powerIdeal Y) (i + 1) ≤
    coreIdeal (forms (toSolutionAtPrime Y)) (topDegree Y) ((Y.liouvilleIdeal ((powerIdeal Y) i) i (6 * ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y))) ⊔ (graphIdeal Y) false (i + 1)).restrictScalars _) := by
  let d : ℝ := (roundExponent D (i + 1) * unit Y) • (11 * (formDegree D))
  refine Y.powerIdeal_le fun z mem form ↦ mem_coreIdeal form fun y (hy : y ∈ (forms (toSolutionAtPrime Y)) ((topDegree Y) - d)) ↦ ?_
  obtain ⟨w, hw, x, hx, rfl⟩ := exists_eq_of_mem_powerIdeal_succ hi mem
  set e := ((20 * (formDegree D) * (roundExponent D i * unit Y)) + 2 * (roundExponent D i * unit Y))
  let c := (topDegree Y) - d + (20 * (formDegree D) * (roundExponent D i * unit Y)) • ((1 : ℕ) + 4 • (formDegree D))
  have degree : y * ((toJetRing (toSolutionAtPrime Y) (X none)) * (denominatorForm (toSolutionAtPrime Y)) ^ 4) ^ (20 * (formDegree D) * (roundExponent D i * unit Y)) ∈ (forms (toSolutionAtPrime Y)) c := open SetLike in
    mul_mem_graded hy <| pow_mem_graded _ <| mul_mem_graded
      (Y.toJetRing_mem (isWeightedHomogeneous_X ..)) (pow_mem_graded _ Y.denominatorForm_mem)
  have left : (topDegree Y) - c = (formDegree D) * ((6 * e : ℕ) + e - ((roundExponent D i * unit Y) : ℕ)) := by
    push_cast [roundExponent_succ, e, c, d, nsmul_eq_mul]
    ring
  have low : (topDegree Y) - c ≤ (formDegree D) * ((6 * e : ℕ) + e - 2 * Y.graphOrder) := by
    grw [left, ← two_mul_graphOrder_le, Nat.cast_mul 2, Nat.cast_two]
  have old : x ∈ Y.liouvilleIdeal ((powerIdeal Y) i) i (6 * e) := ⟨Ideal.mem_sup_left hx, Ideal.mem_sup_left hx⟩
  rw [mul_add y, ← mul_assoc y]
  exact add_mem (mul_mem_liouvilleIdeal_sup hi hw low degree)
    (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ old))
omit hi
theorem clearedIdeal_le_pointIdeal (vanish : ∀ z ∈ (powerIdeal Y) s, z ∈ (forms (toSolutionAtPrime Y)) (topDegree Y) → z ∈ Y.pointIdeal) :
    (clearedIdeal (toSolutionAtPrime Y)) s ≤ Y.pointIdeal := by
  have power_le : (powerIdeal Y) s ≤ Y.pointIdeal := Y.powerIdeal_le vanish
  have product_le : .span {Y.clearingFactor} * (clearedIdeal (toSolutionAtPrime Y)) s ≤ Y.pointIdeal :=
    Ideal.IsPrime.le_of_pow_le power_le
  refine ((Ideal.IsPrime.mul_le inferInstance).1 product_le).resolve_left ?_
  simpa only [Ideal.span_singleton_le_iff_mem] using Y.clearingFactor_notMem
theorem isNegligible_powerIdeal (hi : i ≤ s) :
    IsNegligible i (6 * (Fintype.card (WittIndex (Coordinate D) n)) + 7 * i + 2) fun Y : SolutionWithDuality S ↦ Y.powerIdeal i := by
  induction i with
  | zero =>
    have graph (b) := isNegligible_graphIdeal (S := S) (i := 0) b (lt_add_one _)
    exact ((graph true).sup (graph false)).mono powerIdeal_zero_le
  | succ i ih =>
    let g := 6 * ((20 * (formDegree D) + 2) * D.roundExponent i)
    have large : k ^ 2 ≤ g := by lia [D.le_roundExponent i]
    have le_next : g ≤ D.roundExponent (i + 1) * 11 := by lia [D.roundExponent_succ i]
    have small : g ≤ S.N := by
      grw [← S.roundExponent_mul_add_le_N hi, ← D.le_formDegree, ← D.k_pos.nat_succ_le]
      exact mod_cast le_next.trans le_self_add
    let I (Y : SolutionWithDuality S) := Y.liouvilleIdeal (Y.powerIdeal i) i (g * Y.unit)
    have liouville : IsNegligible i (6 * (Fintype.card (WittIndex (Coordinate D) n)) + 7 * i + 2 + 6) I :=
      (ih (by omega)).liouville (by omega) large small
    have sum : IsNegligible (i + 1) (6 * (Fintype.card (WittIndex (Coordinate D) n)) + 7 * (i + 1) + 2)
        fun Y ↦ I Y ⊔ Y.graphIdeal false (i + 1) :=
      liouville.succ.sup (isNegligible_graphIdeal false (by omega))
    refine sum.of_le_coreIdeal fun Y ↦ ?_
    let m := D.roundExponent i * Y.unit
    have exponent : g * Y.unit = 6 * (20 * (formDegree D) * m + 2 * m) := by ring
    simpa only [I, exponent] using powerIdeal_succ_le_coreIdeal hi
end SolutionWithDuality
omit [DecidableEq ι] in
theorem ScaledSolution.hasVanishingChain (S : ScaledSolution D R) (N : ℕ) :
    D.HasVanishingChain N := by
  classical
  have negligible := SolutionWithDuality.isNegligible_powerIdeal (S := S) le_rfl
  have lt_card : 2 * s < Fintype.card (WittIndex D.Coordinate n) := by
    grw [D.card_wittIndex, ← S.depth_pos.nat_succ_le, Fintype.card_option,
      ← (Fintype.card_pos_iff.2 ⟨D.u⟩).nat_succ_le]
    lia
  obtain ⟨_, vanish, ⟨Y, rfl⟩, large⟩ := ((negligible.eventually_mem_pointIdeal (by omega)).and
    (S.eventually_exists_solutionWithDuality.and (eventually_le_prime fun _ ↦ (N + 1 : ℕ)))).exists
  exact Y.hasVanishingChain_of_eval_eq_zero (Y.clearedIdeal_le_pointIdeal (vanish Y rfl))
    (mod_cast large)
end WittVanishing.PolynomialSystem
end
end

-- New.WittVanishing.OneDenominator.Main
section
open NumberField WittJet
namespace WittVanishing
private theorem mul_le_pow_of_mul_le {s n w k : ℕ} (w_pos : 0 < w) (n_le : n ≤ w)
    (hk : 2 ^ 12 * w ≤ k) : 2 ^ 113 * (w * n) ≤ k ^ (4 * s + 11) := calc
  _ ≤ 2 ^ 113 * w ^ 2 := by grw [n_le, sq]
  _ ≤ 2 ^ (12 * 11) * w ^ 11 := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
      (Nat.pow_le_pow_right w_pos (by omega))
  _ ≤ k ^ 11 := by grw [pow_mul, ← mul_pow, hk]
  _ ≤ _ := Nat.pow_le_pow_right (by omega) le_add_self
theorem hasVanishing_of_smallInterpolants {F : Type} [Field F] [NumberField F]
    {R : Subring (𝓞 F)} {a s n k e : ℕ} {Λ : ℝ} {S : DigitHeight.HeightScales F n}
    (interpolants : S.SmallInterpolants R) (hk : 2 ^ 13 * (s + 3) * a * n ≤ k)
    (le_e : k ^ (160 * ((s + 3) ^ 2 * a * n)) ≤ e) (le_W : k ^ 3 * e ≤ S.W)
    (Λ_le : Λ ≤ S.J / (k ^ 3 * e : ℕ))
    {M : 𝓞 F} (M_mem : M ∈ R.logHouseBall (k * (e * S.J) - 1)) (ne_zero : M ≠ 0) :
    ∃ t : ℕ, Real.log t ∈ Set.Icc (e * S.J) (2 * (e * S.J)) ∧ HasVanishing R a s n k Λ M t := by
  have J_pos := S.J_pos
  have size_le := calc k * (e * S.J) - 1
    _ ≤ (k * e : ℕ) * S.J := by simp [mul_assoc]
    _ ≤ S.W * S.J := by grw [Nat.le_self_pow three_ne_zero k, le_W]
    _ ≤ S.J ^ 2 := S.scales.le_monomial
  obtain ⟨t₀, coprime, log_mem⟩ :
      ∃ t₀ : ℕ, IsCoprime (t₀ : 𝓞 F) M ∧ S.W ^ 4 * Real.log t₀ ∈ Set.Icc S.J (2 * S.J) :=
    S.exists_isCoprime_mul_log_mem_Icc ne_zero (R.logHouseBall_mono size_le M_mem).2
  let t := t₀ ^ (e * S.W ^ 4)
  have log_eq : Real.log t = e * (S.W ^ 4 * Real.log t₀) := by simp [t, mul_assoc]
  have le_log : e * S.J ≤ Real.log t := by grw [log_eq, log_mem.1]
  refine ⟨t, ⟨le_log, by grw [log_eq, log_mem.2, mul_left_comm]⟩, ?_⟩
  intro ι _ D variables_le y z (solution : D.IsSolution R t Λ M y z)
  let w := Fintype.card (WittIndex D.Coordinate n)
  have a_pos : 0 < a := (Fintype.card_pos_iff.2 ⟨D.u⟩).trans_le variables_le
  have w_le : w ≤ 2 * (s + 3) * a * n := by
    grw [show w = _ from D.card_wittIndex, Fintype.card_option, variables_le]
    exact Nat.mul_le_mul_right _ (by nlinarith only [a_pos])
  have mul_card_le : 2 ^ 12 * w ≤ k := by linarith
  have w_pos : 0 < w := S.depth_pos.trans_le D.n_le_card_wittIndex
  have k_pos : 0 < k := D.k_pos
  let ε := k ^ (4 * s + 11)
  have ε_pos : 0 < ε := pow_pos k_pos _
  have pow_le : ε ^ (20 * w) ≤ k ^ 3 * e := calc
    _ ≤ k ^ (160 * ((s + 3) ^ 2 * a * n)) := by
      grw [← pow_mul, w_le]
      exact Nat.pow_le_pow_right k_pos (by lia)
    _ ≤ e := le_e
    _ ≤ k ^ 3 * e := Nat.le_mul_of_pos_left e (pow_pos k_pos 3)
  let X : JetScales R n D.Coordinate :=
    { S with
      interpolants, t₀, log_mem
      maxExponent := k ^ 3 * e * S.W ^ 4
      maxExponent_le := by grw [le_W, ← pow_succ']
      errorRatio := ε
      nonempty_wittIndex := Fintype.card_pos_iff.1 w_pos
      mul_le_errorRatio := mul_le_pow_of_mul_le w_pos D.n_le_card_wittIndex mul_card_le
      pow_le := by grw [pow_le] }
  have M_mem' : M ∈ R.logHouseBall (k * Real.log t - 1) :=
    R.logHouseBall_mono (by grw [le_log]) M_mem
  have Λ_le' : Λ ≤ S.J / ε := by grw [Λ_le, ← pow_le, ← Nat.le_self_pow (by omega)]
  let scaled : D.ScaledSolution R :=
    { X with
      e := e * S.W ^ 4, exponent_eq := mul_assoc ..
      mul_card_le, le_errorRatio := le_rfl
      y, z, isSolution := solution.mono Λ_le'
      denValue := M, ne_zero, coprime, denValue_mem := M_mem' }
  exact scaled.hasVanishingChain
end WittVanishing
end

-- New.WittVanishing.Range
section
open NumberField Module Real
namespace WittVanishing
open OrderWithModulus
variable (F : Type) [Field F] [NumberField F]
theorem smallInterpolantsAbove_criticalValues (n : ℕ) :
    SmallInterpolantsAbove n 1 (criticalValues F n).toSubring :=
  smallInterpolantsAbove_of_isCriticalValue one_ne_zero
    (by simpa [house] using by positivity) (by simp [criticalValues, IsCriticalValue])
class HasSmallInterpolants : Prop where
  top (n) : SmallInterpolantsAbove n (logDegreeRootDiscr F) (⊤ : Subring (𝓞 F))
  exists_order (n : ℕ) : ∃ R : OrderWithModulus F,
    placeAverage R.modulusSize ≤ n ^ 2 * log (rootDiscr F) ∧ SmallInterpolantsAbove n 1 R.toSubring
instance (priority := low) : HasSmallInterpolants F where
  exists_order n :=
    ⟨_, placeAverage_modulusSize_criticalValues_le F n, smallInterpolantsAbove_criticalValues F n⟩
  top n := by
    obtain ⟨m, ne, size_le, flat⟩ := (criticalValues F n).exists_ne_zero_mul_mem
    replace size_le : house (m : F) ≤ exp ((n ^ 2 + 1) * logDegreeRootDiscr F) := by
      grw [size_le, minkowskiThreshold, placeAverage_modulusSize_criticalValues_le,
        log_rootDiscr_le_logDegreeRootDiscr, add_one_mul, add_comm]
    exact smallInterpolantsAbove_of_isCriticalValue ne size_le fun x _ ↦ flat x
instance : HasSmallInterpolants ℚ where
  top _ := smallInterpolantsAbove_rat
  exists_order _ := ⟨top ℚ, by simp [modulusSize_top], smallInterpolantsAbove_rat⟩
variable {F} {a s n Y : ℕ} {Λ H : ℝ}
structure InVanishingRange (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) : Prop where
  depth_pos : 0 < n
  mul_depth_le : 256 * n ≤ Y
  width_mem : a ∈ Set.Ioc s Y
  coeffSize_nonneg : 0 ≤ Λ
  degree_le : Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H
  exists_threshold : ∃ E, 1 ≤ E ∧ SmallInterpolantsAbove n E R.toSubring ∧
    Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + E) ≤ H
  minkowskiThreshold_le : R.minkowskiThreshold ≤ H / Y ^ 2 / 2
namespace InVanishingRange
variable {R : OrderWithModulus F} (range : InVanishingRange R a s n Y Λ H)
include range
theorem size_pos : 0 < Y := by linarith [range.mul_depth_le, range.depth_pos]
theorem add_one_le : Λ + 1 ≤ H := by
  obtain ⟨E, hE, -, small⟩ := range.exists_threshold
  have nonneg := range.coeffSize_nonneg
  grw [hE, ← small]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (mod_cast range.size_pos))
def magnitudes : Magnitudes ![256, 1] where
  var := ![Y, H]
  le_var
    | 0 => show (256 : ℝ) ≤ Y from mod_cast by linarith [range.mul_depth_le, range.depth_pos]
    | 1 => show (1 : ℝ) ≤ H by linarith [range.add_one_le, range.coeffSize_nonneg]
instance : range.magnitudes.IsMonomial Y 1 (Pi.single 0 1) := range.magnitudes.isMonomial_var 0
instance : range.magnitudes.IsBoundedBy n |1| (Pi.single 0 1) :=
  have le : n ≤ Y := by linarith [range.mul_depth_le]
  range.magnitudes.boundedBy_of_nonneg_of_le (x := Y) (mod_cast le)
instance : range.magnitudes.IsMonomial H 1 (Pi.single 1 1) := range.magnitudes.isMonomial_var 1
theorem height_pos : 0 < H := range.magnitudes.pos_of_isMonomial
theorem logDegreeRootDiscr_le : logDegreeRootDiscr F ≤ H / Y ^ 2 / 2 :=
  R.logDegreeRootDiscr_le_minkowskiThreshold.trans range.minkowskiThreshold_le
theorem exists_heightScales {Q : ℕ} (hQ : Q = Y ^ (2 ^ 12 * ((s + 3) ^ 2 * a * n))) {J : ℝ}
    (H_le : H ≤ Q * J) : Q * Λ ≤ J ∧ ∃ S : DigitHeight.HeightScales F n,
      S.J = J ∧ Q ≤ S.W ∧ Nonempty (S.SmallInterpolants R.toSubring) := by
  have Y_pos := range.size_pos
  have hn := range.depth_pos
  have le_J {x : ℝ} (le : Q * x ≤ H) : x ≤ J :=
    le_of_mul_le_mul_left (le.trans H_le) (by simp [hQ, Y_pos])
  have A_pos : 0 < (s + 3) ^ 2 * a := by positivity [range.width_mem.1.pos]
  set A := (s + 3) ^ 2 * a
  let z := Y ^ (2 ^ 12 * A)
  have Q_eq : Q = z ^ n := by rw [hQ, ← pow_mul, mul_assoc _ A]
  have le_z := calc 2 ^ 21 * n ^ 2
    _ ≤ Y ^ 5 := mod_cast (range.magnitudes.le_monomial : (2 ^ 21 * n ^ 2 : ℝ) ≤ Y ^ 5)
    _ ≤ z := Nat.pow_le_pow_right Y_pos (by omega)
  set ℓ := 1 + log (finrank ℚ F)
  have pow_le_J : (z * ℓ) ^ (2 ^ 21 * n) ≤ J := le_J <|
    calc Q * (z * ℓ) ^ (2 ^ 21 * n)
      _ = Y ^ (2 ^ 12 * (1 + 2 ^ 21) * (A * n)) * ℓ ^ (2 ^ 21 * n) := by
          simp only [hQ, z, Nat.cast_pow]
          ring_nf
      _ ≤ Y ^ (2 ^ 35 * (A * n)) * ℓ ^ (2 ^ 21 * n) := by
          gcongr _ ^ (?_ * _) * _
          exacts [mod_cast Y_pos, by norm_num]
      _ ≤ H := range.degree_le
  obtain ⟨S, z_le, rfl⟩ : ∃ S : DigitHeight.HeightScales F n, z ≤ S.L ∧ S.J = J :=
    DigitHeight.exists_heightScales hn (by nlinarith only [le_z, hn]) pow_le_J
  have Q_le := calc Q
    _ ≤ S.L ^ n := Q_eq ▸ Nat.pow_le_pow_left z_le n
    _ ≤ S.W := mod_cast S.pow_le_W (y := S.L) S.scales.le_monomial
  obtain ⟨E, hE, interpolants, add_le⟩ := range.exists_threshold
  have hΛ := range.coeffSize_nonneg
  have add_le_J : Q * (Λ + E) ≤ S.J := le_J <|
    calc Q * (Q * (Λ + E))
      _ = Y ^ (2 ^ 13 * (A * n)) * (Λ + E) := by
          simp only [hQ, Nat.cast_pow]
          ring
      _ ≤ H := add_le
  have le_Q := calc 2 * (n ^ 2 + 1)
    _ ≤ z := by nlinarith only [le_z, hn]
    _ ≤ Q := Q_eq ▸ Nat.le_self_pow hn.ne' z
  have E_le := calc 2 * (n ^ 2 + 1) * E
    _ ≤ Q * E := mul_le_mul_of_nonneg_right (mod_cast le_Q) (by positivity)
    _ ≤ S.J := by linarith [(by positivity : 0 ≤ Q * Λ)]
  have Λ_le : Q * Λ ≤ S.J := by linarith [(by positivity : 0 ≤ Q * E)]
  have discr_le := calc logDegreeRootDiscr F
    _ ≤ H / Y ^ 2 / 2 := range.logDegreeRootDiscr_le
    _ ≤ H := range.magnitudes.le_monomial
    _ ≤ Q * S.J := H_le
    _ ≤ S.W * S.J := mul_le_mul_of_nonneg_right (mod_cast Q_le) S.J_pos.le
  exact ⟨Λ_le, S, rfl, Q_le, interpolants S discr_le E_le⟩
theorem exists_hasVanishing {M : 𝓞 F} (M_mem : M ∈ R.logHouseBall (Y ^ 12 * H - 1))
    (ne_zero : M ≠ 0) : ∃ t : ℕ, log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) ∧
      HasVanishing R.toSubring a s n (Y ^ 20) Λ M t := by
  have Y_pos := range.size_pos
  have hn := range.depth_pos
  obtain ⟨lt_a, a_le⟩ := range.width_mem
  let N := (s + 3) ^ 2 * a * n
  let k := Y ^ 20
  let e := k ^ (160 * N)
  have le_k : 2 ^ 13 * (s + 3) * a * n ≤ k := by
    grw [lt_a, a_le]
    exact_mod_cast (range.magnitudes.le_monomial : (2 ^ 13 * (Y + 3) * Y * n : ℝ) ≤ Y ^ 20)
  have H_pos := range.height_pos
  obtain ⟨J, J_nonneg, unit_eq⟩ : ∃ J ≥ 0, H / Y ^ 8 = e * J :=
    ⟨_, by positivity, (mul_div_cancel₀ _ (by positivity)).symm⟩
  have size_eq : Y ^ 12 * H = k * (e * J) := by simp [k, ← unit_eq, field]
  let Q := Y ^ (2 ^ 12 * N)
  have N_pos : 0 < N := by positivity [lt_a.pos]
  have le_Q := calc k ^ 3 * e
    _ = Y ^ (60 + 3200 * N) := by ring
    _ ≤ Q := Nat.pow_le_pow_right Y_pos (by omega)
  have H_le := calc H
    _ ≤ Y ^ 12 * H := range.magnitudes.le_monomial
    _ = (k * e : ℕ) * J := by rw [size_eq, Nat.cast_mul, mul_assoc]
    _ ≤ Q * J := by grw [Nat.le_self_pow three_ne_zero k, le_Q]
  obtain ⟨mul_le, S, rfl, le_W, ⟨interpolants⟩⟩ := range.exists_heightScales rfl H_le
  have Λ_le : Λ ≤ S.J / (k ^ 3 * e : ℕ) := by
    grw [le_div_iff₀' (by positivity), le_Q, mul_le]
    exact range.coeffSize_nonneg
  have M_small : M ∈ R.logHouseBall (k * (e * S.J) - 1) := size_eq ▸ M_mem
  rw [unit_eq]
  exact hasVanishing_of_smallInterpolants interpolants le_k le_rfl (le_Q.trans le_W) Λ_le M_small
    ne_zero
end InVanishingRange
theorem pow_mul_add_logDegreeRootDiscr_le (hΛ : 0 ≤ Λ) {y c κ : ℕ} (hy : 2 ≤ y) (hc : c + 3 ≤ κ) :
    y ^ c * (Λ + logDegreeRootDiscr F) ≤ y ^ κ * (Λ + degreeDiscrError F κ) :=
  have one_le := one_le_degreeDiscrError F κ
  calc _ ≤ y ^ c * (2 ^ 3 * (Λ + degreeDiscrError F κ)) := by
        gcongr
        linarith [logDegreeRootDiscr_le_mul_degreeDiscrError F (show 0 < κ by omega)]
    _ ≤ y ^ (c + 3) * (Λ + degreeDiscrError F κ) := by
        grw [pow_add, mul_assoc, show (2 : ℝ) ≤ y from mod_cast hy]
    _ ≤ _ := by
        gcongr
        exact mod_cast by omega
variable [HasSmallInterpolants F]
theorem inVanishingRange_top (hn : 0 < n) (hY : 256 * n ≤ Y) (ha : a ∈ Set.Ioc s Y)
    (hΛ : 0 ≤ Λ) (large : Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) *
      (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H)
    (small : Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + logDegreeRootDiscr F) ≤ H) :
    InVanishingRange (.top F) a s n Y Λ H where
  depth_pos := hn
  mul_depth_le := hY
  width_mem := ha
  coeffSize_nonneg := hΛ
  degree_le := large
  exists_threshold := ⟨_, one_le_logDegreeRootDiscr F, HasSmallInterpolants.top n, small⟩
  minkowskiThreshold_le := by
    have two_le : (2 : ℝ) ≤ Y := mod_cast by omega
    have pos : 0 < (s + 3) ^ 2 * a * n := by positivity [ha.1.pos]
    have le : (Y : ℝ) ^ 2 * 2 ≤ Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) := by
      grw [two_le, ← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have one_le := one_le_logDegreeRootDiscr F
    grw [minkowskiThreshold_top, div_div, le_div_iff₀' (by positivity), le, ← small, ← hΛ, zero_add]
theorem inVanishingRange_of_pow_mul_le (hn : 0 < n) (hΛ : 0 ≤ Λ) {b y κ : ℕ} (hb : n + 8 ≤ b)
    (hs : s < b) (hy : 2 ≤ y) (hκ : b ^ 18 ≤ κ)
    (large : y ^ κ * (Λ + degreeDiscrError F κ) ≤ H) :
    InVanishingRange (.top F) b s n (y ^ b) Λ H := by
  have le_κ := calc 2 ^ 38 * b ^ 5
    _ ≤ 9 ^ 13 * b ^ 5 := by omega
    _ ≤ b ^ 13 * b ^ 5 := by
        gcongr
        omega
    _ ≤ κ := by rwa [← pow_add]
  have b_le : b ≤ b ^ 5 := Nat.le_self_pow (by omega) b
  let N := (s + 3) ^ 2 * b * n
  have N_le := calc b * N
    _ ≤ b * ((2 * b) ^ 2 * b * b) := by
        unfold N
        gcongr <;> omega
    _ = 4 * b ^ 5 := by ring
  have exponent_le : b * (2 ^ 35 * N) + 3 ≤ κ := by lia
  let ℓ := 1 + log (finrank ℚ F)
  have ℓ_le : ℓ ^ (2 ^ 21 * n) ≤ Λ + degreeDiscrError F κ := by
    grw [one_add_log_pow_le_degreeDiscrError, ← hΛ, zero_add]
    exact degreeDiscrError_mono F (show 2 ^ 21 * n ≤ κ by omega)
  have degree_le := calc y ^ (b * (2 ^ 35 * N)) * ℓ ^ (2 ^ 21 * n)
    _ ≤ y ^ κ * (Λ + degreeDiscrError F κ) := by
        gcongr
        · exact mod_cast by omega
        · omega
    _ ≤ H := large
  have threshold_le := calc y ^ (b * (2 ^ 13 * N)) * (Λ + logDegreeRootDiscr F)
    _ ≤ y ^ κ * (Λ + degreeDiscrError F κ) := pow_mul_add_logDegreeRootDiscr_le hΛ hy (by lia)
    _ ≤ H := large
  have le_size := calc 256 * n
    _ ≤ 2 ^ 8 * 2 ^ n := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ y ^ b := by grw [← pow_add, add_comm, hb, hy]
  rw [pow_mul, ← Nat.cast_pow] at degree_le threshold_le
  exact inVanishingRange_top hn le_size ⟨hs, (Nat.lt_pow_self hy).le⟩ hΛ degree_le threshold_le
end WittVanishing
end

-- New.WittVanishing.Gluing.Defs
section
open MvPolynomial NumberField Real Size Fintype
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) (x : ι ⊕ δ → F)
structure Gluing : Prop extends InVanishingRange R a s n Y Λ H where
  width_le : 𝒜.width ≤ a
  size : 𝒜.SizeLE Y (R.logHouseBall Λ)
  hasLargeMultipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x
namespace Gluing
def extendedDen : δ ⊕ 𝒜.J → MvPolynomial (ι ⊕ 𝒜.J) (𝓞 F) :=
  Sum.elim (fun i ↦ rename .inl (𝒜.den i)) fun j ↦ X (.inr j)
variable {𝒜} {j : 𝒜.J}
def logQuotientBound : Option (Option (𝒜.chartFamily j).CoordIndex) → ℝ
  | none => -((𝒜.chartFamily j).γ + H / Y ^ 2 / 2)
  | some o => o.elim 0 (𝒜.chartFamily j).coordWeight
variable {R a s n Y Λ H x} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢
theorem card_le : card δ + card ι + card 𝒜.J ≤ Y := by
  grind [𝒢.width_le, 𝒢.width_mem.2, Atlas.width]
variable (j) in
theorem card_prod_le :
    card ((𝒜.chartFamily j).ChartIndex × Option (Option (𝒜.chartFamily j).CoordIndex)) ≤ Y := by
  grw [card_prod, card_option, card_option, ← 𝒢.width_mem.2, ← 𝒢.width_le, Atlas.width,
    ← Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ j), ← le_add_self]
variable (j) in
theorem card_chartIndex_le : card (𝒜.chartFamily j).ChartIndex ≤ Y :=
  (Fintype.card_le_of_surjective _ Prod.fst_surjective).trans (𝒢.card_prod_le j)
theorem coord_mem_smallPolysOver (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o : Option _, o.elim 1 ((𝒜.chartFamily j).coord f) ∈ smallPolysOver Y (R.logHouseBall Λ) _
  | none => one_mem_smallPolyValues
  | some i => 𝒢.size.coord j f i
omit 𝒢 in
variable (x) in
def chartValue (ϑ : F) (f : (𝒜.chartFamily j).ChartIndex) :
    Option (Option (𝒜.chartFamily j).CoordIndex) → F
  | none => ϑ / (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))
  | some o => aeval x (o.elim 1 ((𝒜.chartFamily j).coord f))
variable (j) in
theorem exists_ne_zero_isNear_chartValue : ∃ ϑ ≠ 0, ∀ v : Place F, ∃ f, (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) ≠ 0 ∧
    ∀ o, R.IsNear (logQuotientBound Y H o) (chartValue x ϑ f o) v := by
  obtain ⟨chart, near, multiplier_ne, le_mean⟩ := 𝒢.hasLargeMultipliers.exists_chart j
  let r (v : Place F) := log (v.abs (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) (chart v)))) + v.arch * logQuotientBound Y H (j := j) none
  have finite := hasFiniteSupport_log_abs_apply ((fun ntIndexF2 => (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) ntIndexF2)))) chart
  have harch : Function.HasFiniteSupport fun v : Place F ↦
      (v.arch : ℝ) * logQuotientBound Y H (j := j) none :=
    Place.hasFiniteSupport_arch.mul_left (fun _ ↦ logQuotientBound Y H (j := j) none)
  have volume : R.minkowskiThreshold ≤ placeAverage r := by
    rw [placeAverage_add finite harch, placeAverage_arch_mul, logQuotientBound]
    linarith [le_mean, 𝒢.minkowskiThreshold_le]
  obtain ⟨ϑ, ne_zero, ϑ_le⟩ : ∃ ϑ ≠ 0, ∀ v : Place F, v.abs ϑ ≤ exp (r v - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (finite.add harch) (by simp [r, add_mem]) volume
  refine ⟨ϑ, ne_zero, fun v ↦ ⟨chart v, multiplier_ne v, fun
    | none => .of_abs_le ?_
    | some none => ?_
    | some (some i) => near v i⟩⟩
  ·
    have pos := v.abs.pos (multiplier_ne v)
    grw [chartValue, map_div₀, div_le_iff₀' pos, ϑ_le, add_sub_assoc, exp_add, exp_log pos]
  · simpa [chartValue] using! R.isNear_one v
variable (j) in
def commonMultiple : F := (𝒢.exists_ne_zero_isNear_chartValue j).choose
theorem commonMultiple_ne_zero : (commonMultiple j 𝒢) ≠ 0 :=
  (𝒢.exists_ne_zero_isNear_chartValue j).choose_spec.1
variable (j) in
theorem exists_isNear_chartValue (v : Place F) : ∃ f, (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) ≠ 0 ∧
    ∀ o, R.IsNear (logQuotientBound Y H o) (chartValue x (commonMultiple j 𝒢) f o) v :=
  (𝒢.exists_ne_zero_isNear_chartValue j).choose_spec.2 v
def extendedPoint : ι ⊕ 𝒜.J → F := Sum.elim (x ∘ .inl) (𝒢.commonMultiple ·)
theorem extendedDen_mul_inv : ∀ i, aeval 𝒢.extendedPoint (extendedDen 𝒜 i) *
    Sum.elim (x ∘ .inr) (𝒢.commonMultiple ·)⁻¹ i = 1
  | .inl i => by simpa [extendedDen, aeval_rename] using! 𝒢.hasLargeMultipliers.isPoint i
  | .inr j => by simp [extendedDen, extendedPoint, 𝒢.commonMultiple_ne_zero]
theorem abs_logQuotientBound_le :
    ∀ o : Option (Option (𝒜.chartFamily j).CoordIndex), |logQuotientBound Y H o| ≤ 2 * H
  | none => by
    grw [logQuotientBound, abs_neg, abs_add_le, 𝒢.hasLargeMultipliers.abs_γ_le]
    exact 𝒢.magnitudes.le_monomial
  | some none => abs_zero.trans_le 𝒢.magnitudes.pos_of_isMonomial.le
  | some (some i) => (𝒢.hasLargeMultipliers.abs_coordWeight_le j i).trans 𝒢.magnitudes.le_monomial
theorem affineAbsLogHeight_point_le : affineAbsLogHeight x ≤ Y * (2 * Y ^ 2 * H) := by
  have card_le := 𝒢.card_le
  have pos := 𝒢.height_pos
  have coords_le : affineAbsLogHeight (fun l ↦ x (.inl l)) ≤ Y * H :=
    affineAbsLogHeight_le_mul (by grind [card_sum]) 𝒢.hasLargeMultipliers.height_le
  have entry_le : ∀ l, absLogHeight₁ (x l) ≤ 2 * Y ^ 2 * H
    | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
    | .inr i => calc absLogHeight₁ (x (.inr i))
      _ = absLogHeight₁ (aeval (fun l ↦ x (.inl l)) (𝒜.den i)) := by
          rw [eq_inv_of_mul_eq_one_right (𝒢.hasLargeMultipliers.isPoint i), absLogHeight₁_inv]
          rfl
      _ ≤ Y * (affineAbsLogHeight (fun l ↦ x (.inl l)) + (Λ + 1)) :=
          absLogHeight₁_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg (𝒢.size.den i) _
      _ ≤ Y * (Y * H + H) := by grw [coords_le, 𝒢.add_one_le]
      _ ≤ _ := 𝒢.magnitudes.le_monomial
  exact affineAbsLogHeight_le_mul (by grind [card_sum]) entry_le
theorem absLogHeight₁_aeval_le {P : MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (hP : P ∈ smallPolysOver Y (R.logHouseBall Λ) _) :
    absLogHeight₁ (aeval x P) ≤ 3 * Y ^ 4 * H := by
  grw [absLogHeight₁_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg hP,
    𝒢.affineAbsLogHeight_point_le, 𝒢.add_one_le]
  exact 𝒢.magnitudes.le_monomial
variable (j) in
theorem absLogHeight₁_commonMultiple_le : absLogHeight₁ (commonMultiple j 𝒢) ≤ 4 * Y ^ 5 * H := by
  have pos := 𝒢.height_pos
  have local_le (v : Place F) : v.abs (commonMultiple j 𝒢) ≤ exp (v.arch * (2 * H) + log⁺ (⨆ f, v.abs (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)))) := by
    obtain ⟨f, ne, near⟩ := 𝒢.exists_isNear_chartValue j v
    have quotient_le : v.abs ((commonMultiple j 𝒢) / (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))) ≤ exp (v.arch * (2 * H)) := by
      grw [← le_of_abs_le (𝒢.abs_logQuotientBound_le none)]
      exact (near none).abs_le
    grw [← div_mul_cancel₀ (commonMultiple j 𝒢) ne, map_mul, quotient_le, v.abs_le_exp_posLog_iSup ((fun ntIndexF2 => (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) ntIndexF2)))), exp_add]
  have multipliers_le : affineAbsLogHeight ((fun ntIndexF2 => (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) ntIndexF2)))) ≤ Y * (3 * Y ^ 4 * H) :=
    affineAbsLogHeight_le_mul (𝒢.card_chartIndex_le j) fun f ↦
      𝒢.absLogHeight₁_aeval_le (𝒢.size.mult j f)
  have harch : Function.HasFiniteSupport fun v : Place F ↦ (v.arch : ℝ) * (2 * H) :=
    Place.hasFiniteSupport_arch.mul_left (fun _ ↦ 2 * H)
  have hmult := (Place.hasFiniteSupport_log_iSup_abs
    (fun f ↦ aeval x ((𝒜.chartFamily j).multiplier f))).posLog
  grw [absLogHeight₁_le_placeAverage
      (fun _ ↦ add_nonneg (by positivity) posLog_nonneg) local_le (harch.add hmult),
    placeAverage_add harch hmult, placeAverage_arch_mul, ← affineAbsLogHeight_eq_placeAverage,
    multipliers_le]
  exact 𝒢.magnitudes.le_monomial
theorem absLogHeight₁_chartValue_le (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o, absLogHeight₁ (chartValue x (commonMultiple j 𝒢) f o) ≤ 7 * Y ^ 5 * H
  | none => by
    grw [chartValue, absLogHeight₁_div_le, 𝒢.absLogHeight₁_commonMultiple_le,
      𝒢.absLogHeight₁_aeval_le (𝒢.size.mult j f)]
    exact 𝒢.magnitudes.le_monomial
  | some o =>
    (𝒢.absLogHeight₁_aeval_le (𝒢.coord_mem_smallPolysOver f o)).trans 𝒢.magnitudes.le_monomial
theorem exists_projectiveCoord : ∃ y : Option (ι ⊕ 𝒜.J) → 𝓞 F, y none ≠ 0 ∧
    (∀ l, y (some l) = 𝒢.extendedPoint l * y none) ∧
    ∀ o, y o ∈ R.logHouseBall (5 * Y ^ 6 * H) := by
  have pos := 𝒢.height_pos
  have height_le : affineAbsLogHeight 𝒢.extendedPoint ≤ Y * (4 * Y ^ 5 * H) :=
    affineAbsLogHeight_le_mul (by grind [𝒢.card_le, card_sum]) fun
      | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
      | .inr j => 𝒢.absLogHeight₁_commonMultiple_le j
  refine R.exists_projective_coordinates _ ?_
  grw [height_le, 𝒢.minkowskiThreshold_le]
  exact 𝒢.magnitudes.le_monomial
def projectiveCoord : Option (ι ⊕ 𝒜.J) → 𝓞 F := 𝒢.exists_projectiveCoord.choose
theorem projectiveCoord_none_ne_zero : 𝒢.projectiveCoord none ≠ 0 :=
  𝒢.exists_projectiveCoord.choose_spec.1
theorem projectiveCoord_some (l) :
    𝒢.projectiveCoord (some l) = 𝒢.extendedPoint l * 𝒢.projectiveCoord none :=
  𝒢.exists_projectiveCoord.choose_spec.2.1 l
theorem projectiveCoord_mem (o) : 𝒢.projectiveCoord o ∈ R.logHouseBall (5 * Y ^ 6 * H) :=
  𝒢.exists_projectiveCoord.choose_spec.2.2 o
theorem prod_extendedDen_mem (I : Finset (δ ⊕ 𝒜.J)) :
    ∏ i ∈ I, extendedDen 𝒜 i ∈ smallPolysOver (Y ^ 2) (R.logHouseBall Λ) _ :=
  have den_mem : ∀ i, extendedDen 𝒜 i ∈ smallPolysOver Y (R.logHouseBall Λ) _
    | .inl i => rename_mem_smallPolysOver (𝒢.size.den i) _
    | .inr _ => smallPolysOver_mono 𝒢.size_pos subset_rfl (X_mem_smallPolysOver _)
  have card_le : card (δ ⊕ 𝒜.J) ≤ Y := by grind [𝒢.card_le, card_sum]
  smallPolysOver_mono (by grw [I.card_le_univ, card_le, sq]) subset_rfl
    (prod_mem_smallPolyValues_mul fun i _ ↦ den_mem i)
def integralDenProduct : 𝓞 F :=
  eval 𝒢.projectiveCoord (homogenizedDen (Y ^ 2) (extendedDen 𝒜) none .univ)
theorem integralDenProduct_ne_zero : 𝒢.integralDenProduct ≠ 0 := by
  have Γ_ne : (𝒢.projectiveCoord none : F) ≠ 0 := mod_cast 𝒢.projectiveCoord_none_ne_zero
  rw [← RingOfIntegers.coe_ne_zero_iff, integralDenProduct, eval₂_comp,
    eval₂_homogenizedDen (𝒢.prod_extendedDen_mem _) _ 𝒢.projectiveCoord_some]
  exact mul_ne_zero Γ_ne <| mul_ne_zero (pow_ne_zero _ Γ_ne) <|
    Finset.prod_ne_zero_iff.2 fun i _ ↦ left_ne_zero_of_mul_eq_one (𝒢.extendedDen_mul_inv i)
theorem integralDenProduct_mem_logHouseBall :
    𝒢.integralDenProduct ∈ R.logHouseBall (Y ^ 12 * H - 1) := by
  let B := 5 * Y ^ 6 * H
  have le : Λ ≤ B := (lt_add_one Λ).le.trans (𝒢.add_one_le.trans 𝒢.magnitudes.le_monomial)
  have value_mem : 𝒢.integralDenProduct ∈ R.logHouseBall ((1 + 2 * Y ^ 2 : ℕ) * (B + 1)) :=
    R.eval_mem_logHouseBall (homogenizedDen_mem (𝒢.prod_extendedDen_mem _) _)
      (𝒢.coeffSize_nonneg.trans le) le 𝒢.projectiveCoord_mem
  refine R.logHouseBall_mono ?_ value_mem
  push_cast
  exact le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial
def denomBase : ℕ :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall 𝒢.integralDenProduct_ne_zero).choose
theorem hasVanishing :
    HasVanishing R.toSubring a s n (Y ^ 20) Λ 𝒢.integralDenProduct (denomBase 𝒢) :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall
    𝒢.integralDenProduct_ne_zero).choose_spec.2
theorem log_mem : log (denomBase 𝒢) ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall
    𝒢.integralDenProduct_ne_zero).choose_spec.1
theorem log_pos : 0 < log (denomBase 𝒢) := 𝒢.magnitudes.pos_of_isMonomial.trans_le 𝒢.log_mem.1
theorem mul_log_le_surplus : ((n + 1) * Y ^ 4 + 1) * log (denomBase 𝒢) ≤ H / Y ^ 2 / 2 := by
  grw [𝒢.log_mem.2]
  exact 𝒢.magnitudes.le_monomial
theorem le_mul_log : Y ^ 8 * H ≤ Y ^ 16 * log (denomBase 𝒢) := by
  grw [← 𝒢.log_mem.1]
  exact 𝒢.magnitudes.le_monomial
variable (j) in
structure Partition where
  term : (𝒜.chartFamily j).ChartIndex → Option (Option (𝒜.chartFamily j).CoordIndex) → 𝓞 F
  sum_eq : ∑ f, (term f (some none) : F) = (denomBase 𝒢) ^ Y ^ 16
  mul_eq (f o) : term f none * ((commonMultiple j 𝒢)⁻¹ * ((aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) * chartValue x (commonMultiple j 𝒢) f (some o))) = term f (some o)
  mem (f o) : term f o ∈ R.logHouseBall (Y ^ 16 * log (denomBase 𝒢) + logQuotientBound Y H o + 1)
variable (j) in
theorem nonempty_partition : Nonempty (𝒢.Partition j) := by
  have pos := 𝒢.height_pos
  let Φ := (𝒜.chartFamily j).ChartIndex
  let η := Option (Option (𝒜.chartFamily j).CoordIndex)
  let z (i : Φ × η) := chartValue x (commonMultiple j 𝒢) i.1 i.2
  have height_le : affineAbsLogHeight z ≤ Y * (7 * Y ^ 5 * H) :=
    affineAbsLogHeight_le_mul (𝒢.card_prod_le j) fun i ↦ 𝒢.absLogHeight₁_chartValue_le i.1 i.2
  let W : 𝓞 F := (denomBase 𝒢) ^ Y ^ 16
  let B := Y ^ 16 * log (denomBase 𝒢)
  have W_mem : W ∈ R.logHouseBall B := by
    unfold B
    rw [← Nat.cast_pow]
    exact R.pow_mem_logHouseBall (R.natCast_mem_logHouseBall (le_exp_log _)) _
  have large (o : η) :
      card Φ + R.minkowskiThreshold + absLogHeight z ≤ B + logQuotientBound Y H o :=
    calc _ ≤ Y + H / Y ^ 2 / 2 + Y * (7 * Y ^ 5 * H) := by
          grw [𝒢.card_chartIndex_le, 𝒢.minkowskiThreshold_le, absLogHeight_le_affineAbsLogHeight,
            height_le]
      _ ≤ Y ^ 8 * H - 2 * H := le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial
      _ ≤ B + logQuotientBound Y H o := add_le_add 𝒢.le_mul_log (neg_le_of_abs_le (𝒢.abs_logQuotientBound_le o))
  choose chart ne near using 𝒢.exists_isNear_chartValue j
  obtain ⟨N, sum_eq, unused, integral⟩ : ∃ N : Φ → F, ∑ f, N f = W ∧
      (∀ f ∉ Set.range chart, N f = 0) ∧ ∀ f o,
        ∃ y ∈ R.logHouseBall (B + logQuotientBound Y H o + 1), y = N f * chartValue x (commonMultiple j 𝒢) f o :=
    R.exists_partition_of_unity chart near W_mem large
  choose term mem term_eq using integral
  have cancel (f) : N f * ((commonMultiple j 𝒢) / (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))) * ((commonMultiple j 𝒢)⁻¹ * (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f))) = N f := by
    obtain zero | ne_zero := eq_or_ne (aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)) 0
    ·
      have unchosen : f ∉ Set.range chart := fun ⟨v, hv⟩ ↦ ne v (by rwa [hv])
      simp [unused f unchosen]
    · field_simp [𝒢.commonMultiple_ne_zero]
  exact ⟨{
    term, mem
    sum_eq := by simpa [term_eq, chartValue, W] using sum_eq
    mul_eq f o := by
      rw [term_eq, term_eq, chartValue]
      linear_combination chartValue x (commonMultiple j 𝒢) f (some o) * cancel f }⟩
variable (j) in
def partition : 𝒢.Partition j := (𝒢.nonempty_partition j).some
end Gluing
end WittVanishing
end
end

-- New.WittVanishing.Gluing.GluedSys
section
open MvPolynomial NumberField Real Size Fintype
noncomputable section
namespace WittVanishing.Gluing
variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) {R : OrderWithModulus F} {a s n : ℕ} (Y : ℕ) {Λ H : ℝ} {x : ι ⊕ δ → F}
inductive Coord : Type
  | base
  | clearedCoord (o : Option (ι ⊕ 𝒜.J))
  | partitionTerm (j : 𝒜.J) (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex))
def Coord.dataEquiv :
    (Unit ⊕ Option (ι ⊕ 𝒜.J) ⊕
      (Σ j : 𝒜.J, (𝒜.chartFamily j).ChartIndex × Option (Option (𝒜.chartFamily j).CoordIndex))) ≃
    Coord 𝒜 where
  toFun
    | .inl _ => .base
    | .inr (.inl o) => .clearedCoord o
    | .inr (.inr ⟨j, f, o⟩) => .partitionTerm j f o
  invFun
    | .base => .inl ()
    | .clearedCoord o => .inr (.inl o)
    | .partitionTerm j f o => .inr (.inr ⟨j, f, o⟩)
  left_inv := by
    rintro (⟨⟩ | (o | ⟨j,f,o⟩)) <;> rfl
  right_inv x := by cases x <;> rfl
instance : Fintype (Coord 𝒜) := .ofEquiv _ (Coord.dataEquiv 𝒜)
open Coord
abbrev Entry : Type := (Coord 𝒜 ⊕ ι ⊕ 𝒜.J) ⊕ δ ⊕ 𝒜.J
abbrev ofAtlas : ι ⊕ δ → Entry 𝒜 := Sum.map (.inr ∘ .inl) .inl
variable {𝒜 Y} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢
def denomExponent : Coord 𝒜 → ℕ
  | base => 1
  | clearedCoord _ => Y ^ 16
  | partitionTerm _ _ o => ⌈Y ^ 16 + logQuotientBound Y H o / log (denomBase 𝒢)⌉₊
theorem denomExponent_mem : ∀ l, 𝒢.denomExponent l ∈ Set.Ioc 0 (2 * Y ^ 16)
  | base => ⟨one_pos, mod_cast (𝒢.magnitudes.le_monomial : (1 : ℝ) ≤ 2 * Y ^ 16)⟩
  | clearedCoord _ => ⟨pow_pos 𝒢.size_pos _, Nat.le_mul_of_pos_left _ two_pos⟩
  | partitionTerm _ _ o => by
    let b := logQuotientBound Y H o
    have small : |b / log (denomBase 𝒢)| ≤ Y ^ 16 / 2 := by
      rw [abs_div, abs_of_pos 𝒢.log_pos, div_le_iff₀ 𝒢.log_pos]
      calc |b| ≤ 2 * H := 𝒢.abs_logQuotientBound_le o
        _ ≤ Y ^ 8 * H / 2 := 𝒢.magnitudes.le_monomial
        _ ≤ Y ^ 16 / 2 * log (denomBase 𝒢) := by linarith [𝒢.le_mul_log]
    have pos : (0 : ℝ) < Y ^ 16 := 𝒢.magnitudes.pos_of_isMonomial
    rw [Set.mem_Ioc, denomExponent, Nat.ceil_pos, Nat.ceil_le]
    push_cast
    constructor <;> linarith [abs_le.1 small]
theorem denomExponent_partitionTerm_le {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    𝒢.denomExponent (partitionTerm j f o) ≤ Y ^ 16 + logQuotientBound Y H o / log (denomBase 𝒢) + 1 :=
  (Nat.ceil_lt_add_one (Nat.ceil_pos.1 (𝒢.denomExponent_mem (partitionTerm j f o)).1).le).le
omit 𝒢 in
def chartProduct {j : 𝒜.J} (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex)) : MvPolynomial (Entry 𝒜) (𝓞 F) :=
  X (.inl (.inl (partitionTerm j f none))) *
    match o with
    | none => 1
    | some o => X (.inr (.inr j)) *
        rename (ofAtlas 𝒜) ((𝒜.chartFamily j).multiplier f * o.elim 1 ((𝒜.chartFamily j).coord f))
omit 𝒢 in
variable (Y) in
def relation : Coord 𝒜 → MvPolynomial (Entry 𝒜) (𝓞 F)
  | clearedCoord (some (.inr j)) =>
      X (.inl (.inl base)) ^ Y ^ 16 - ∑ f : (𝒜.chartFamily j).ChartIndex, chartProduct f (some none)
  | partitionTerm j f o => X (.inl (.inl (partitionTerm j f o))) - chartProduct f o
  | _ => 0
abbrev gluedSystem : PolynomialSystem F (Coord 𝒜) n s (Y ^ 20) where
  denomExponent := 𝒢.denomExponent
  u := base
  PointIndex := ι ⊕ 𝒜.J
  DenIndex := δ ⊕ 𝒜.J
  proj := clearedCoord
  den := extendedDen 𝒜
  denDegree := Y ^ 2
  relation := relation Y
  denomExponent_pos l := (𝒢.denomExponent_mem l).1
  denomExponent_u := rfl
  denomExponent_proj _ := rfl; add_le l := by
    grw [(𝒢.denomExponent_mem l).2, denomExponent]
    rify
    exact 𝒢.magnitudes.le_monomial
omit [NumberField F] 𝒢 in
theorem card_coord_le : card (Coord 𝒜) ≤ 𝒜.width := by
  rw [← card_congr (Coord.dataEquiv 𝒜)]
  simp +arith [Atlas.width]
theorem chartProduct_mem_smallPolysOver {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    chartProduct f o ∈ smallPolysOver (1 + (1 + (Y + Y))) (R.logHouseBall Λ) _ := by
  refine mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) ?_
  match o with
  | none => exact one_mem_smallPolyValues
  | some o =>
    let ρ := 𝒜.chartFamily j
    have product_mem :
        ρ.multiplier f * o.elim 1 (ρ.coord f) ∈ smallPolysOver (Y + Y) (R.logHouseBall Λ) _ :=
      mul_mem_smallPolyValues_add (𝒢.size.mult j f) (𝒢.coord_mem_smallPolysOver f o)
    exact mul_mem_smallPolyValues_add (X_mem_smallPolysOver _)
      (rename_mem_smallPolysOver product_mem _)
theorem relation_mem_smallPolysOver (l : Coord 𝒜) :
    relation Y l ∈ smallPolysOver (Y ^ 20) (R.logHouseBall Λ) _ := by
  have size_le : Y ^ 16 + 3 * Y + 3 ≤ Y ^ 20 := by
    rify
    exact 𝒢.magnitudes.le_monomial
  fun_cases relation Y l with
  | case1 j =>
    let Φ := (𝒜.chartFamily j).ChartIndex
    have sum_mem : ∑ f : Φ, chartProduct f (some none) ∈
        smallPolysOver (1 + (1 + (Y + Y)) + card Φ) (R.logHouseBall Λ) _ :=
      sum_mem_smallPolyValues_add_card fun f _ ↦ 𝒢.chartProduct_mem_smallPolysOver f _
    exact sub_mem_smallPolyValues_of_lt (X_pow_mem_smallPolysOver ..) sum_mem
      (by lia [𝒢.card_chartIndex_le j])
  | case2 j f o =>
    exact sub_mem_smallPolyValues_of_lt (X_mem_smallPolysOver _)
      (𝒢.chartProduct_mem_smallPolysOver f o) (by lia)
  | case3 => exact zero_mem_smallPolyValues
def value : Coord 𝒜 → 𝓞 F
  | base => (denomBase 𝒢)
  | clearedCoord o => 𝒢.projectiveCoord o
  | partitionTerm j f o => (𝒢.partition j).term f o
theorem value_mem : ∀ l, 𝒢.value l ∈ R.logHouseBall (𝒢.denomExponent l * log (denomBase 𝒢) + 1)
  | base => R.natCast_mem_logHouseBall ((le_exp_log (denomBase 𝒢)).trans (by simp [denomExponent]))
  | clearedCoord o => by
    refine R.logHouseBall_mono ?_ (𝒢.projectiveCoord_mem o)
    calc 5 * Y ^ 6 * H ≤ Y ^ 8 * H := 𝒢.magnitudes.le_monomial
      _ ≤ Y ^ 16 * log (denomBase 𝒢) := 𝒢.le_mul_log
      _ ≤ _ := by simp [denomExponent]
  | partitionTerm j f o => by
    let b := logQuotientBound Y H o
    refine R.logHouseBall_mono ?_ ((𝒢.partition j).mem f o)
    calc Y ^ 16 * log (denomBase 𝒢) + b + 1 = (Y ^ 16 + b / log (denomBase 𝒢)) * log (denomBase 𝒢) + 1 := by field [𝒢.log_pos.ne']
      _ ≤ ⌈Y ^ 16 + b / log (denomBase 𝒢)⌉₊ * log (denomBase 𝒢) + 1 := by grw [← Nat.le_ceil]
def point : Entry 𝒜 → F :=
  Sum.elim (Sum.elim (𝒢.value ·) 𝒢.extendedPoint) (Sum.elim (x ∘ .inr) (𝒢.commonMultiple ·)⁻¹)
theorem aeval_relation_eq_zero (l) : aeval 𝒢.point (relation Y l) = 0 := by
  have atlas_eq : 𝒢.point ∘ ofAtlas 𝒜 = x := by ext (_ | _) <;> rfl
  have product_eq {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
      aeval 𝒢.point (chartProduct f o) = (𝒢.partition j).term f o := by
    cases o with
    | none => simp [chartProduct, point, value]
    | some o =>
      simpa only [chartProduct, map_mul, aeval_rename, atlas_eq, aeval_X] using!
        (𝒢.partition j).mul_eq f o
  fun_cases relation Y l with
  | case1 j =>
    simp only [map_sub, map_sum, product_eq]
    simp [point, value, Partition.sum_eq]
  | case2 j f o =>
    rw [map_sub, product_eq]
    simp [point, value]
  | case3 => exact map_zero _
theorem isSolution_gluedSystem :
    𝒢.gluedSystem.IsSolution R.toSubring (denomBase 𝒢) Λ 𝒢.integralDenProduct 𝒢.value 𝒢.point where
  den_mem := 𝒢.prod_extendedDen_mem
  relation_mem := 𝒢.relation_mem_smallPolysOver
  mem := 𝒢.value_mem
  isPoint i := by simpa only [eval₂_rename] using! 𝒢.extendedDen_mul_inv i
  apply_inl _ := rfl
  apply_proj := 𝒢.projectiveCoord_some
  eval_den := rfl
  aeval_relation := 𝒢.aeval_relation_eq_zero
  apply_u := rfl
theorem hasVanishingChain : ∀ N, 𝒢.gluedSystem.HasVanishingChain N :=
  𝒢.hasVanishing (Coord 𝒜) 𝒢.gluedSystem (by grw [card_coord_le, 𝒢.width_le]) _ _
    𝒢.isSolution_gluedSystem
end WittVanishing.Gluing
end
end

-- New.WittVanishing.Gluing.Pullback
section
open MvPolynomial NumberField WittJet WittVector Valuation Real Size
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {a s n Y : ℕ} {Λ H : ℝ} {x : ι ⊕ δ → F}
namespace Gluing
open Coord
variable {𝒢 : Gluing 𝒜 R a s n Y Λ H x} (𝒯 : 𝒢.gluedSystem.atlas.VanishingChain n s (Y ^ 20))
abbrev commonMultipleInv (j : 𝒜.J) : WittVector 𝒯.p 𝒯.S := 𝒯.x (.inr (.inr j))
variable {𝒯} {j : 𝒜.J} {G : 𝒯.S} {V : BoundedValuation n 𝒯.x}
variable (rel_le : ∀ l,
  V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n (-((Y ^ 20 : ℕ) * V.bound)) (𝒯.value (relation Y l)))
include rel_le
theorem ghostComponent_base_pow_mul_mem_ball (hG : G ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x)
    {r : ℝ} (hr : 0 ≤ r) (summand_mem : ∀ f, (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ (Y ^ 4 : ℕ) * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) r) :
    (ghostComponent (n - 1)) (𝒯.x (.inl (.inl base))) ^ Y ^ 20 * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) r := by
  let l : Coord 𝒜 := clearedCoord (some (.inr j))
  let error := (ghostComponent (n - 1)) (𝒯.value (relation Y l))
  let term (o : Option _) := o.elim error (fun f =>
    ghostComponent (n - 1) (𝒯.value (chartProduct (j := j) f (some none))))
  have total_eq : (ghostComponent (n - 1)) (𝒯.x (.inl (.inl base))) ^ Y ^ 16 = ∑ o, term o := by
    simp [term, error, l, relation]
  have error_mem : error ^ (Y ^ 4 : ℕ) * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) r := by
    have small : error ∈ V.decayGE (Y ^ 20) := (rel_le l).ghostComponent_mem_ball 𝒢.depth_pos
    refine ball_mono ?_ (mul_mem_ball (pow_mem_ball small (Y ^ 4 : ℕ)) (V.mem_ball hG))
    have one_le : (1 : ℝ) ≤ Y ^ 4 := 𝒢.magnitudes.le_monomial
    have nonneg : 0 ≤ Y ^ 20 * V.bound * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1)) := by positivity
    push_cast
    linarith [le_mul_of_one_le_left nonneg one_le]
  have term_mem : ∀ o, term o ^ (Y ^ 4 : ℕ) * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) r := Option.rec error_mem summand_mem
  simpa only [← total_eq, ← pow_mul, ← pow_add] using sum_pow_mul_mem_ball term_mem
variable (cleared : (𝒜.chartFamily j).ClearsPoles n (Y ^ 2) 𝒯.σ (𝒯.x ∘ ofAtlas 𝒜) V.v
  (ghostComponent (n - 1) (commonMultipleInv 𝒯 j) * G))
include cleared
omit rel_le in
theorem ghostComponent_summand_pow_mul_mem_ball {α ν : ℝ} (hα : 0 ≤ α)
    {f : (𝒜.chartFamily j).ChartIndex} (product_le : ∀ o, V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n
      (α * logQuotientBound Y H o + ν) (𝒯.value (chartProduct f o))) :
    (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ (Y ^ 4 : ℕ) * G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) (((Y ^ 4 : ℕ) * ν - α * (H / Y ^ 2 / 2)) * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1))) := by
  have lt : Y ^ 2 * (1 + n) < (Y ^ 4 : ℕ) :=
    mod_cast (𝒢.magnitudes.le_monomial : (Y ^ 2 * (1 + n) + 1 : ℝ) ≤ Y ^ 4)
  obtain ⟨m, E_eq⟩ := Nat.exists_eq_add_one.2 lt.pos
  have le : Y ^ 2 * (1 + n) ≤ m := by omega
  let ρ := 𝒜.chartFamily j
  let z (i) := eval₂ (baseChange 𝒯.S 𝒯.σ) (𝒯.x ∘ ofAtlas 𝒜) (ρ.coord f i)
  have N_le : V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n ν (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) := by
    simpa [logQuotientBound] using product_le (some none)
  have N_mul_z_le (i) : V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n (α * ρ.coordWeight i + ν) ((Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) * z i) := by
    simpa [logQuotientBound, z, chartProduct, eval₂_rename, mul_assoc] using!
      product_le (some (some i))
  let μ := eval₂ (baseChange 𝒯.S 𝒯.σ) (𝒯.x ∘ ofAtlas 𝒜) (ρ.multiplier f)
  let a := (ghostComponent (n - 1)) μ * ((ghostComponent (n - 1)) (commonMultipleInv 𝒯 j) * G)
  have pow_mul_mem : (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ m * a ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) ((α * ρ.γ + m * ν) * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1))) :=
    N_le.mem_ball_of_common_denominator 𝒢.depth_pos (le.trans_lt' (by positivity [𝒢.size_pos])) le
      N_mul_z_le (cleared f α hα)
  let K := 𝒯.value (chartProduct f none)
  have N_eq : (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) = K * (μ * commonMultipleInv 𝒯 j) := by
    simp [K, μ, ρ, chartProduct, eval₂_rename, mul_comm μ]
  have product_eq : (ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ (m + 1) * G = (ghostComponent (n - 1)) K * ((ghostComponent (n - 1)) (Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))) ^ m * a) := by
    simp only [N_eq, a, map_mul]
    ring
  have K_mem : (ghostComponent (n - 1)) K ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) ((α * -(ρ.γ + H / Y ^ 2 / 2) + ν) * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1))) :=
    (product_le none).ghostComponent_mem_ball 𝒢.depth_pos
  rw [E_eq, product_eq]
  exact ball_mono (le_of_eq (by push_cast; ring)) (mul_mem_ball K_mem pow_mul_mem)
theorem clearsPoles_gluedSystem_of_clearsPoles (hG : G ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x) :
    (𝒢.gluedSystem.atlas.chartFamily ()).ClearsPoles n (Y ^ 20) 𝒯.σ 𝒯.x V.v G := by
  suffices ∀ β ≥ 0, ∀ r ≥ 0,
      (∀ l, V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n (β * (𝒢.denomExponent l + n) + r) (𝒯.x (.inl (.inl l)))) →
        (ghostComponent (n - 1)) (𝒯.x (.inl (.inl base))) ^ Y ^ 20 * G ∈
          V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) ((β * (Y ^ 20 - 1) + Y ^ 20 * r) * ((Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1))) by
    simpa [ChartFamily.ClearsPoles]
  intro β hβ r hr variable_le
  let α := β / log (denomBase 𝒢)
  let ν := β * (Y ^ 16 + n + 1) + r
  have product_le (f : (𝒜.chartFamily j).ChartIndex) (o) : V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n
      (α * logQuotientBound Y H o + ν) (𝒯.value (chartProduct f o)) := by
    let l := partitionTerm j f o
    have product_eq :
        𝒯.value (chartProduct f o) = 𝒯.x (.inl (.inl l)) - 𝒯.value (relation Y l) := by
      simp [l, relation]
    rw [product_eq]
    refine .mono ((variable_le l).sub ((rel_le l).mono ?decay)) ?exponent
    case decay => exact (neg_nonpos.2 (by positivity)).trans (by positivity)
    case exponent =>
      grw [𝒢.denomExponent_partitionTerm_le]
      exact le_of_eq (by ring)
  have budget : (Y ^ 4 : ℕ) * ν - α * (H / Y ^ 2 / 2) ≤ β * (Y ^ 20 - 1) + Y ^ 20 * r := by
    have surplus : (n + 1) * Y ^ 4 + 1 ≤ H / Y ^ 2 / 2 / log (denomBase 𝒢) :=
      (le_div_iff₀ 𝒢.log_pos).2 𝒢.mul_log_le_surplus
    have E_le : (Y ^ 4 : ℝ) ≤ Y ^ 20 := 𝒢.magnitudes.le_monomial
    push_cast
    linear_combination β * surplus + r * E_le
  have nonneg : (0 : ℝ) ≤ Y ^ 20 - 1 := sub_nonneg.2 𝒢.magnitudes.le_monomial
  refine ghostComponent_base_pow_mul_mem_ball (j := j) rel_le hG (by positivity) fun f ↦ ?_
  exact ball_mono (by grw [budget])
    (ghostComponent_summand_pow_mul_mem_ball cleared (div_nonneg hβ 𝒢.log_pos.le) (product_le f))
end Gluing
end WittVanishing
end
end

-- New.WittVanishing.Main
section
open NumberField MvPolynomial WittVector
section
namespace WittVanishing
end WittVanishing
open WittVanishing
variable {F : Type} [Field F] [NumberField F] {ι δ κ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {x : ι ⊕ δ → F} {a s n Y : ℕ} {Λ H : ℝ}
open Gluing in
theorem WittVanishing.Atlas.exists_vanishingChain (range : InVanishingRange R a s n Y Λ H)
    (width_le : 𝒜.width ≤ a) (size : 𝒜.SizeLE Y (R.logHouseBall Λ))
    (large_multipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x)
    (N : ℕ) : ∃ 𝒯 : 𝒜.VanishingChain n s (Y ^ 2), N < 𝒯.p := by
  have 𝒢 : Gluing 𝒜 R a s n Y Λ H x := ⟨range, width_le, size, large_multipliers⟩
  obtain ⟨𝒯, N_lt, rel_tiny⟩ := 𝒢.hasVanishingChain N
  have den_eq (i) : 𝒢.gluedSystem.atlas.den (.inl i) = rename (.inr ∘ .inl) (𝒜.den i) :=
    rename_rename ..
  refine ⟨𝒯.pullback den_eq fun j i G hG clears ↦ ?_, N_lt⟩
  let ϑ := ghostComponent (n - 1) (𝒯.x (.inl (.inr (.inr j))))
  let ω := ghostComponent (n - 1) (commonMultipleInv 𝒯 j)
  have inverse : ϑ * ω = 1 := by
    simpa [extendedDen] using congrArg (ghostComponent (n - 1)) (𝒯.isPoint (.inr j))
  have entry_mem (l) : ghostComponent (n - 1) (𝒯.x l) ∈ valuesDegreeLE n 1 𝒯.x :=
    ghostComponent_mem_valuesDegreeLE range.depth_pos l
  have budget : 1 + Y ^ 2 ≤ Y ^ 20 := mod_cast (𝒢.magnitudes.le_monomial : (1 + Y ^ 2 : ℝ) ≤ Y ^ 20)
  obtain ⟨G, rfl, mem⟩ : ∃ G', ω * G' = G ∧ G' ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x :=
    ⟨ϑ * G, by linear_combination G * inverse,
      valuesDegreeLE_mono budget (mul_mem_valuesDegreeLE (entry_mem _) hG)⟩
  obtain ⟨decays, vanishes⟩ : (∀ V ∈ 𝒯.T (i + 1), G ∈ V.decayGE (Y ^ 20)) ∧ (i < s → 𝒯.π G = 0) :=
    𝒯.cleared () i G mem fun V hV ↦
      clearsPoles_gluedSystem_of_clearsPoles (rel_tiny · i V hV) (clears V hV) mem
  refine ⟨fun V hV ↦ ?_, fun lt ↦ by rw [map_mul, vanishes lt, mul_zero]⟩
  refine Valuation.ball_mono ?_ (Valuation.mul_mem_ball (V.mem_ball (entry_mem _)) (decays V hV))
  grw [← budget]
  exact le_of_eq (by push_cast; ring)
theorem NumberField.exists_absLogHeight_eq_placeAverage [Finite κ] (y : κ → F)
    (ne_zero : ∃ c, y c ≠ 0) : ∃ c : Place F → κ,
      (∀ v, y (c v) ≠ 0) ∧ absLogHeight y = placeAverage fun v ↦ Real.log (v.abs (y (c v))) := by
  have := ne_zero.nonempty
  choose c largest using fun v : Place F ↦ exists_eq_ciSup_of_finite (f := fun c ↦ v.abs (y c))
  have pos (v : Place F) : 0 < v.abs (y (c v)) :=
    largest v ▸ v.abs.iSup_apply_pos (Function.ne_iff.2 ne_zero)
  exact ⟨c, fun v ↦ v.abs.pos_iff.1 (pos v),
    by simp only [largest, absLogHeight_eq_placeAverage]⟩
theorem WittVanishing.Atlas.affineAbsLogHeight_lt [Fintype κ] {N : ℕ}
    (range : InVanishingRange R a (s + 1) n Y Λ H)
    (size : 𝒜.SizeLE Y (R.logHouseBall Λ)) (room : 𝒜.width + 2 * Fintype.card κ + 3 ≤ a)
    (large : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x) {μ : κ → MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (μ_mem : ∀ c, μ c ∈ Size.smallPolysOver Y (R.logHouseBall Λ) _)
    (integral : ∀ 𝒯 : 𝒜.VanishingChain n (s + 1) (Y ^ 2), N < 𝒯.p →
      ∀ V ∈ 𝒯.T s, ∀ c, V.v ((𝒯.value (μ c)).coeff 0) ≤ 1) :
    affineAbsLogHeight (fun c ↦ aeval x (μ c)) < H / Y ^ 2 := by
  by_contra! high
  let ρ : ChartFamily (𝓞 F) (ι ⊕ δ) :=
    { ChartIndex := Option κ, CoordIndex := Empty, coord _ := nofun, coordWeight := 0, γ := 0
      multiplier := (·.elim 1 μ) }
  let ℬ : Atlas (𝓞 F) ι δ :=
    { J := Option 𝒜.J, den := 𝒜.den, chartFamily := Option.rec ρ 𝒜.chartFamily }
  have width_le : ℬ.width ≤ a := room.trans' (by simp +arith [width, ℬ, ρ])
  have size' : ℬ.SizeLE Y (R.logHouseBall Λ) :=
    { size with
      coord := Option.rec nofun size.coord
      mult := Option.rec (Option.rec Size.one_mem_smallPolyValues μ_mem) size.mult }
  have le_height : 0 + H / Y ^ 2 ≤ absLogHeight fun c ↦ aeval x (ρ.multiplier c) := by
    simpa [ρ, ← Option.elim_comp (aeval x)] using! high
  have large' : ℬ.HasLargeMultipliers R H (H / Y ^ 2) x :=
    { large with
      abs_coordWeight_le := Option.rec nofun large.abs_coordWeight_le
      abs_γ_le
        | some j => large.abs_γ_le j
        | none => abs_zero.trans_le range.height_pos.le
      exists_chart
        | some j => large.exists_chart j
        | none => (exists_absLogHeight_eq_placeAverage _ ⟨none, by simp [ρ]⟩).imp
            fun _ ⟨ne, mean⟩ ↦ ⟨nofun, ne, le_height.trans_eq mean⟩ }
  obtain ⟨𝒯, lt⟩ := exists_vanishingChain range width_le size' large' N
  have clears (V) (hV : V ∈ 𝒯.T s) : ρ.ClearsPoles n (Y ^ 2) 𝒯.σ 𝒯.x V.v 1 := by
    rintro c α hα r hr -
    have le_one : V.v ((𝒯.value (ρ.multiplier c)).coeff 0) ≤ 1 :=
      match c with
      | none => by simp [ρ]
      | some c => integral { 𝒯 with cleared j := 𝒯.cleared (some j) } lt V hV c
    grw [mul_one, Valuation.mem_ball, WittVector.ghostComponent_eq_pow, map_pow, pow_le_one' le_one]
    exact Real.one_le_exp (by positivity)
  have zero : 𝒯.π 1 = 0 := (𝒯.cleared none s 1 one_mem_valuesDegreeLE clears).2 s.lt_succ_self
  simp at zero
end
end

-- New.Vojta.TangentVectors.Atlas
section
open MvPolynomial NumberField WittVanishing Fintype Matrix Size
noncomputable section
namespace LogTangent
variable {A ν ι κ : Type} [CommRing A] [Fintype ν] [Fintype ι] [Fintype κ] [DecidableEq ν]
  [DecidableEq ι] {P : ShortTangentParameters κ} {j : ℕ}
structure MonomialChart (κ : Type) (r : ℕ) where
  (sheared scaled moving : Bool)
  e : κ → Set.Icc (-r : ℤ) r
def MonomialChart.scale {r : ℕ} (χ : MonomialChart κ r) (u : Aˣ) : Aˣ := bif χ.scaled then u else 1
def MonomialChart.dataEquiv (κ : Type) (r : ℕ) :
    (Bool × Bool × Bool × (κ → Set.Icc (-r : ℤ) r)) ≃ MonomialChart κ r where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  invFun x := (x.sheared, x.scaled, x.moving, x.e)
  left_inv _ := rfl
  right_inv _ := rfl
instance [DecidableEq κ] {r : ℕ} : Fintype (MonomialChart κ r) :=
  .ofEquiv _ (MonomialChart.dataEquiv κ r)
variable (P) in
theorem card_monomialChart_le [DecidableEq κ] :
    card (MonomialChart κ P.exponentBound) ≤ P.growthScale 0 := by
  set r := P.exponentBound
  have card_Icc : card (Set.Icc (-r : ℤ) r) = 2 * r + 1 := by
    rw [card_ofFinset, Int.card_Icc]
    omega
  have card_eq : card (MonomialChart κ r) = 2 ^ 3 * (2 * r + 1) ^ card κ := by
    simp [← card_congr (MonomialChart.dataEquiv κ r), card_Icc, ← mul_assoc, -card_ofFinset]
  have two_le : 2 ≤ r := P.two_le_exponentBound
  have factor_le : 2 * r + 1 ≤ r ^ 3 :=
    calc 2 * r + 1 ≤ 2 ^ 2 * r := by omega
      _ ≤ r ^ 2 * r := by gcongr
  calc _ = 2 ^ 3 * (2 * r + 1) ^ card κ := card_eq
    _ ≤ r ^ 3 * (r ^ 3) ^ card κ := by gcongr
    _ = (r ^ 3) ^ (card κ + 1) := (pow_succ' ..).symm
    _ ≤ P.growthScale 0 := P.pow_le_growthScale_zero
def centre (f : ν → MvPolynomial ι A) (sheared : Bool) : ν ⊕ ι → MvPolynomial ι A :=
  bif sheared then Sum.elim f 0 else 0
omit [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι] in
@[simp] theorem centre_inr (f : ν → MvPolynomial ι A) (sheared j) :
    centre f sheared (.inr j) = 0 := by
  cases sheared <;> rfl
variable (κ) in
inductive AtlasVariable
  | point (l : κ)
  | scale
  | frame (l k : κ)
  | scaleLogDeriv (k : κ)
def AtlasVariable.dataEquiv (κ : Type) :
    (κ ⊕ Unit ⊕ (κ × κ) ⊕ κ) ≃ AtlasVariable κ where
  toFun
    | .inl i => .point i
    | .inr (.inl _) => .scale
    | .inr (.inr (.inl p)) => .frame p.1 p.2
    | .inr (.inr (.inr j)) => .scaleLogDeriv j
  invFun
    | .point i => .inl i
    | .scale => .inr (.inl ())
    | .frame i j => .inr (.inr (.inl (i, j)))
    | .scaleLogDeriv j => .inr (.inr (.inr j))
  left_inv := by
    rintro (i | (⟨⟩ | (⟨i,j⟩ | j))) <;> rfl
  right_inv x := by cases x <;> rfl
instance : Fintype (AtlasVariable κ) := .ofEquiv _ (AtlasVariable.dataEquiv κ)
inductive InverseVariable
  | scale
  | frame
def InverseVariable.dataEquiv : Bool ≃ InverseVariable where
  toFun
    | false => .scale
    | true => .frame
  invFun
    | .scale => false
    | .frame => true
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
instance : Fintype InverseVariable := .ofEquiv _ InverseVariable.dataEquiv
structure FrameLengths (P : ShortTangentParameters κ) (j : ℕ) where
  cutoff : NNReal
  excess : κ → NNReal
abbrev FrameLengths.length (s : FrameLengths P j) (k : κ) : ℝ := s.cutoff + s.excess k
def FrameLengths.coeffBound (s : FrameLengths P j) : ℝ :=
  P.M * ∑ k, s.excess k + P.targetOrder j * s.cutoff
variable {P : ShortTangentParameters (ν ⊕ ι)} (f : ν → MvPolynomial ι A)
  (s : FrameLengths P j) (σ : MonomialChart (ν ⊕ ι) P.exponentBound)
variable (A) in
def MonomialChart.scalePow (n : ℤ) : (MvPolynomial (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) A) := WittVanishing.unitVarPow A .scale .scale σ.scaled n
variable (A) in
def MonomialChart.scaleLogDeriv (k : ν ⊕ ι) : (MvPolynomial (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) A) :=
  bif σ.moving then X (.inl (.scaleLogDeriv k)) else 0
abbrev ofBase : MvPolynomial ι A →ₐ[A] (MvPolynomial (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) A) := rename fun j ↦ .inl (.point (.inr j))
def MonomialChart.coord (l : ν ⊕ ι) : (MvPolynomial (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) A) :=
  σ.scalePow A (-σ.e l) * (X (.inl (.point l)) - ofBase (centre f σ.sheared l))
abbrev FrameLengths.tangentChartFamily :
    ChartFamily A (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) where
  ChartIndex := MonomialChart (ν ⊕ ι) P.exponentBound
  CoordIndex := AtlasVariable (ν ⊕ ι)
  coord σ
    | .point l => σ.coord f l
    | .scale => σ.scalePow A 1
    | .frame l k => σ.scalePow A (-σ.e l) * (X (.inl (.frame l k)) -
        ∑ j, ofBase (pderiv j (centre f σ.sheared l)) * X (.inl (.frame (.inr j) k))) -
          (σ.e l).1 • (σ.coord f l * σ.scaleLogDeriv A k)
    | .scaleLogDeriv k => σ.scalePow A 1 * σ.scaleLogDeriv A k
  coordWeight
    | .point _ | .scale => 0
    | .frame _ k | .scaleLogDeriv k => s.length k
  multiplier σ := σ.scalePow A (P.degreeUnit + P.poleOrder σ.sheared (σ.e ·))
  γ := s.coeffBound
def tangentAtlas : Atlas A (AtlasVariable (ν ⊕ ι)) InverseVariable where
  J := Unit
  den
    | .scale => X .scale
    | .frame => det (of fun l k ↦ X (.frame l k))
  chartFamily _ := s.tangentChartFamily f
variable {f s}
variable {S : Set A}
omit [Fintype κ] in
theorem MonomialChart.natAbs_e_le {r : ℕ} (σ : MonomialChart κ r) (l : κ) :
    (σ.e l : ℤ).natAbs ≤ r := by grind
theorem coord_mem_smallPolysOver (hf : ∀ i, f i ∈ smallPolysOver P.H S ι) (i) :
    (s.tangentChartFamily f).coord σ i ∈ smallPolysOver P.atlasSize S _ := by
  have e_le (l) : (σ.e l).1.natAbs ≤ P.growthScale 0 :=
    (σ.natAbs_e_le l).trans P.exponentBound_le_growthScale_zero
  have power_mem (l) : σ.scalePow A (-σ.e l) ∈ smallPolysOver (P.growthScale 0) S _ :=
    unitVarPow_mem_smallPolysOver _ (by simpa using e_le l)
  have scale_mem : σ.scalePow A 1 ∈ smallPolysOver (P.growthScale 0) S _ :=
    unitVarPow_mem_smallPolysOver _ (P.growthScale.one_le 0)
  have centre_mem (l) : centre f σ.sheared l ∈ smallPolysOver (P.growthScale 0) S ι :=
    match σ.sheared, l with
    | true, .inl i => smallPolysOver_mono P.H_le_growthScale_zero subset_rfl (hf i)
    | true, .inr _ | false, _ => zero_mem_smallPolyValues
  have value_mem (l) : (ofBase (centre f σ.sheared l) : (MvPolynomial (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) A)) ∈ smallPolysOver (P.growthScale 0) S _ :=
    rename_mem_smallPolysOver (centre_mem l) _
  have derivative_mem (l j) :
      (ofBase (pderiv j (centre f σ.sheared l)) : (MvPolynomial (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) A)) ∈ smallPolysOver (P.growthScale 1) S _ :=
    rename_mem_smallPolysOver (pderiv_mem_smallPolysOver (centre_mem l) j) _
  have card_le : card ι ≤ P.growthScale 0 := P.card_right_le_growthScale_zero
  have rate_mem (k) : σ.scaleLogDeriv A k ∈ smallPolysOver (P.growthScale 0) S _ := by
    cases eq : σ.moving <;> simp only [MonomialChart.scaleLogDeriv, eq, cond] <;> (first | (solve | (focus open Size in ((try unfold smallPolysOver at *); (with_reducible exact zero_mem_smallPolyValues)))) | (solve | (focus open Size in ((try unfold smallPolysOver at *); refine mem_smallPolyValues_of_mem ?_; simp [*]))))
  cases i <;> simp only [MonomialChart.coord, zsmul_eq_mul] <;> (first | (solve | (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply sub_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) | (solve | (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) | (solve | (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyValues); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply sub_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply intCast_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply sub_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) | (solve | (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
theorem width_tangentAtlas_le : (tangentAtlas f s).width ≤ P.atlasSize := by
  have card_le := P.card_le_growthScale_zero
  set n := card (ν ⊕ ι)
  have card_eq : card (AtlasVariable (ν ⊕ ι)) = n + (1 + (n * n + n)) := by
    simp [n, ← card_congr (AtlasVariable.dataEquiv (ν ⊕ ι))]
  calc _ = 2 + card (AtlasVariable (ν ⊕ ι)) + 1 + 2 +
        card (MonomialChart (ν ⊕ ι) P.exponentBound) * (card (AtlasVariable (ν ⊕ ι)) + 2) := rfl
    _ ≤ P.atlasSize := by
        rw [card_eq]
        (focus have := (card_monomialChart_le P); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
theorem sizeLE_tangentAtlas (hf : ∀ i, f i ∈ smallPolysOver P.H S ι) :
    (tangentAtlas f s).SizeLE P.atlasSize S := by
  have card_le := P.card_le_growthScale_zero
  have den_mem : ∀ j, (tangentAtlas f s).den j ∈ smallPolysOver P.atlasSize S _
    | .scale => mem_smallPolyValues_of_mem (.inr ⟨_, rfl⟩)
    | .frame => det_mem_smallPolyValues_of_le (fun _ _ ↦ X_mem_smallPolysOver _) (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have exponent_le (σ : MonomialChart (ν ⊕ ι) P.exponentBound) :
      (P.degreeUnit + P.poleOrder σ.sheared (σ.e ·) : ℤ).natAbs ≤ P.atlasSize :=
    calc _ ≤ P.degreeUnit + (P.poleOrder σ.sheared (σ.e ·)).natAbs := Int.natAbs_add_le ..
      _ ≤ P.atlasSize := by
          (focus have := (P.degreeUnit_le_growthScale_zero); have := (P.natAbs_poleOrder_le σ.sheared σ.natAbs_e_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact
    { den := den_mem
      coord _ σ := coord_mem_smallPolysOver σ hf
      mult _ σ := unitVarPow_mem_smallPolysOver _ (exponent_le σ) }
end LogTangent
end
end
