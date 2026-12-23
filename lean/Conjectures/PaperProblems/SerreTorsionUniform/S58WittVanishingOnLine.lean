import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S55Chart

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/WittVanishingOnLine.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open MvPolynomial WittJet Real Module NumberField WittVanishing WittVanishing.Atlas OrderWithModulus
  Size
open WittVector (ghostComponent)

noncomputable section

namespace Abc

structure FormBounds where

  m : ℕ

  (D j : ℕ)

  (r e : ℕ)
  e_pos : 0 < e
  e_le : e ≤ r

namespace FormBounds

variable (B : FormBounds) (A : Type) [CommRing A]

def bound : ℕ := 64 * (B.r + B.m * B.e + (B.D + B.j))

structure ImitatesDifferential {p : ℕ} [Fact p.Prime] (P : JetRing (AlgebraicClosure (ZMod p)) Unit (B.m + 1)) :
    Prop where
  ne_zero : P ≠ 0
  degree : P ∈ totalWeightLE p (AlgebraicClosure (ZMod p)) _ ((B.D + B.j) * p ^ B.m)

  value_mem (f : Chart B.r B.e) ⦃S : Type⦄ [CommRing S] [Algebra (AlgebraicClosure (ZMod p)) S] [CharP S p]
    (v : Valuation S NNReal) (U : (WittVector p S)ˣ) (a w : WittVector p S)
    {s : ℝ} (hs : 0 ≤ s)
    (size : ∀ l, v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) s (f.localInteger a U.val w l)) :
    ghostComponent B.m (U ^ f.poleExponent B.D B.j).val *
        WittJet.eval (AlgebraicClosure (ZMod p)) _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P ∈
      v.ball (AlgebraicClosure (ZMod p)) (B.bound ^ 2 * s * p ^ B.m)

abbrev chartFamily : ChartFamily A (Fin 3 ⊕ Unit) where
  ChartIndex := Chart B.r B.e
  CoordIndex := Fin 4
  coord f := f.localInteger (Nat.cast f.shifted * .X (.inl 1)) (unitVarPow A 2 () f.scaled 1)
    ((.X (.inl 0) - Nat.cast f.c) * unitVarPow A 2 () f.scaled (-f.k))
  coordWeight := 0
  multiplier f := unitVarPow A 2 () f.scaled (B.bound ^ 2 * f.poleExponent B.D B.j + B.bound)
  γ := 0

abbrev atlas : Atlas A (Fin 3) Unit where
  J := Unit
  den _ := .X 2
  chartFamily _ := B.chartFamily A

variable {A} in

abbrev point (x y : A) (u : Aˣ) : Fin 3 ⊕ Unit → A := Sum.elim ![x, y, u] fun _ ↦ u⁻¹.val

variable {B A}

section Values

variable {R : Type} [CommRing R] (φ : A →+* R) (x y : R) (u : Rˣ) (f : Chart B.r B.e)

theorem eval₂_point_unitVarPow (n : ℤ) :
    eval₂ φ (point x y u) (unitVarPow A 2 () f.scaled n) = (f.scale u ^ n).val :=
  eval₂_unitVarPow _ n φ u rfl rfl

theorem eval₂_coord (l) : eval₂ φ (point x y u) ((B.chartFamily A).coord f l) =
    f.localInteger (f.shifted.val * y) (f.scale u).val (f.coordinate x u) l := by
  fin_cases l <;> simp [Chart.localInteger, Chart.coordinate, eval₂_point_unitVarPow, -zpow_neg]

end Values

variable (B)

theorem r_pos : 0 < B.r := B.e_pos.trans_le B.e_le

theorem mul_le_bound : 64 * (B.r + B.m + (B.D + B.j)) ≤ B.bound := by
  grw [bound, ← Nat.le_mul_of_pos_right B.m B.e_pos]

theorem le_bound : 64 ≤ B.bound := by linarith [B.mul_le_bound, B.r_pos]

theorem pow_mono {i j : ℕ} (le : i ≤ j := by omega) : B.bound ^ i ≤ B.bound ^ j :=
  Nat.pow_le_pow_right (by linarith [B.le_bound]) le

abbrev sizeBound : ℕ := B.bound ^ (2 * B.m + 7)

theorem bound_le_sizeBound : B.bound ≤ B.sizeBound := Nat.le_self_pow (by omega) _

abbrev widthBound : ℕ := 160 * (B.r * B.e)

theorem width_add_le : (B.atlas A).width + 5 ≤ B.widthBound := by

  have card_eq : Fintype.card (Chart B.r B.e) = 2 * ((2 * B.r + 1) * (B.e * (2 * 2))) := by
    rw [← Fintype.card_congr (chartEquiv B.r B.e)]
    simp [show (B.r + 1 + B.r : ℤ).toNat = 2 * B.r + 1 by omega]

  have width_eq : (B.atlas A).width = 7 + Fintype.card (Chart B.r B.e) * 6 := by simp [width]
  have e_le : B.e ≤ B.r * B.e := Nat.le_mul_of_pos_left _ B.r_pos
  linarith [B.e_pos]

theorem natAbs_poleExponent_add_le (f : Chart B.r B.e) :
    (f.poleExponent B.D B.j).natAbs + (B.r + 1) * (B.D + B.j) ≤ B.bound ^ 2 := by

  have k_le : f.k.val.natAbs ≤ B.r := by grind
  have poles_le : f.i + min f.k.val.natAbs 1 ≤ B.r := by grind [B.e_le]
  calc _ ≤ B.D * B.r + B.r * (B.D + B.j) + (B.r + 1) * (B.D + B.j) := by
        grw [Chart.poleExponent, natAbs_poleOrder_le le_self_add fun _ ↦ k_le, poles_le]
        simp
    _ ≤ (3 * B.r + 1) * (B.D + B.j) := by linarith [(B.j * B.r).zero_le]
    _ ≤ B.bound * B.bound := by gcongr <;> linarith [B.mul_le_bound, B.le_bound]
    _ = B.bound ^ 2 := (sq _).symm

theorem poleExponent_add_le (f : Chart B.r B.e) :
    (f.poleExponent B.D B.j + (B.r + 1) * (B.D + B.j) : ℝ) ≤ B.bound ^ 2 :=
  mod_cast by grind [B.natAbs_poleExponent_add_le f]

theorem pow_four_add_le_sizeBound : B.bound ^ 4 + 2 * B.bound ≤ B.sizeBound :=
  calc _ ≤ 3 * B.bound ^ 4 := by linarith [B.pow_mono (i := 1) (j := 4)]
    _ ≤ B.bound * B.bound ^ 4 := Nat.mul_le_mul_right _ (by linarith [B.le_bound])
    _ ≤ _ := (pow_succ' ..).ge.trans B.pow_mono

theorem eliminationDegree_lt :
    eliminationDegree (Fintype.card Unit * (B.m + 1)) (B.bound ^ 3) < B.sizeBound ^ 2 := by
  have le_bound : B.m + 64 ≤ B.bound := by linarith [B.mul_le_bound, B.r_pos]
  have base_le : (B.m + 1) * B.bound ^ 3 + 2 ≤ B.bound ^ 4 :=
    calc _ ≤ (B.m + 3) * B.bound ^ 3 := by linarith [B.pow_mono (i := 0) (j := 3)]
      _ ≤ B.bound * B.bound ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' ..).symm
  calc _ = ((B.m + 1) * B.bound ^ 3 + 2) ^ (B.m + 3) := by simp [eliminationDegree]
    _ ≤ (B.bound ^ 4) ^ (B.m + 3) := Nat.pow_le_pow_left base_le _
    _ < (B.bound ^ (2 * B.m + 7)) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem coord_mem_smallPolysOver (C : Set A) (f l) :
    (B.chartFamily A).coord f l ∈ smallPolysOver B.sizeBound C (Fin 3 ⊕ Unit) := by

  have r_pos := B.r_pos
  have mul_le := B.mul_le_bound
  let ball (N : ℕ) := smallPolysOver N C (Fin 3 ⊕ Unit)
  have mono {N N'} (le : N ≤ N') : ball N ⊆ ball N' := smallPolysOver_mono le subset_rfl
  let U := unitVarPow A (2 : Fin 3) () f.scaled
  let a : MvPolynomial (Fin 3 ⊕ Unit) A := Nat.cast f.shifted * .X (.inl 1)
  let w := (.X (.inl 0) - Nat.cast f.c) * U (-f.k)
  let b := w - a
  have a_mem : a ∈ ball 2 :=
    mul_mem_smallPolyValues_add (natCast_mem_smallPolyValues f.shifted.is_le)
      (X_mem_smallPolysOver _)
  have sub_mem : .X (.inl 0) - Nat.cast f.c ∈ ball 2 :=
    sub_mem_smallPolyValues_of_lt (X_mem_smallPolysOver _) (natCast_mem_smallPolyValues f.c.is_le)
      one_lt_two
  have w_mem : w ∈ ball (2 + B.r) :=
    mul_mem_smallPolyValues_add sub_mem (unitVarPow_mem_smallPolysOver _ (by grind))

  have b_mem : b ∈ ball B.bound := sub_mem_smallPolyValues_of_lt w_mem a_mem (by omega)
  have U_mem : U 1 ∈ ball B.bound := unitVarPow_mem_smallPolysOver _ (by omega)

  have size_le : f.i.val * B.bound + B.bound ≤ B.sizeBound :=
    (B.pow_mono (i := 2)).trans' (by nlinarith [f.i.2, B.e_le])
  have form {P Q} (hP : P ∈ ball B.bound) (hQ : Q ∈ ball B.bound) :
      P ^ f.i.val * Q ∈ ball B.sizeBound :=
    mono size_le (mul_mem_smallPolyValues_add (pow_mem_smallPolyValues_mul hP _) hQ)
  change ![a, U 1 ^ f.i.val * U 1, U 1 ^ f.i.val * b, b ^ f.i.val * b] l ∈ _
  fin_cases l
  · exact mono (by omega) a_mem
  · exact form U_mem U_mem
  · exact form U_mem b_mem
  · exact form b_mem b_mem

theorem sizeLE (C : Set A) : (B.atlas A).SizeLE B.sizeBound C := by
  have one_le : 1 ≤ B.sizeBound := B.pow_mono (i := 0)

  have exponent_le (f : Chart B.r B.e) :
      (B.bound ^ 2 * f.poleExponent B.D B.j + B.bound).natAbs ≤ B.sizeBound :=
    calc _ ≤ B.bound ^ 2 * (f.poleExponent B.D B.j).natAbs + B.bound :=
          (Int.natAbs_add_le ..).trans (by simp [Int.natAbs_mul])
      _ ≤ B.bound ^ 2 * B.bound ^ 2 + B.bound := by
          grw [le_of_add_le_left (B.natAbs_poleExponent_add_le f)]
      _ ≤ B.sizeBound := by linarith [B.pow_four_add_le_sizeBound]
  exact
    { den _ := smallPolysOver_mono one_le subset_rfl (X_mem_smallPolysOver 2)
      coord _ := B.coord_mem_smallPolysOver C
      mult _ f := unitVarPow_mem_smallPolysOver _ (exponent_le f) }

variable (F : Type) [Field F] [NumberField F]

def threshold : ℝ :=
  B.sizeBound ^ (2 ^ 35 * ((2 + 3) ^ 2 * B.widthBound * (B.m + 1))) *
    (1 + log (finrank ℚ F)) ^ (2 ^ 21 * (B.m + 1))

theorem pow_mul_le_threshold {n : ℕ} (le : n ≤ 2 ^ 35 * ((2 + 3) ^ 2 * B.widthBound * (B.m + 1))) :
    B.sizeBound ^ n * (1 + log (finrank ℚ F)) ≤ B.threshold F :=
  mul_le_mul (pow_le_pow_right₀ (mod_cast B.pow_mono (i := 0)) le)
    (le_self_pow₀ (one_le_one_add_log_finrank F) (by simp)) (by positivity) (by positivity)

theorem threshold_le {n E s : ℕ} (bound_le : B.bound ≤ 2 ^ n)
    (exponent_le : 2 ^ 48 * n * (B.r * B.e) * (B.m + 4) ^ 2 ≤ E)
    (degree_le : 2 ^ 21 * (B.m + 1) ≤ s) :
    B.threshold F ≤ 2 ^ E * (1 + log (finrank ℚ F)) ^ s := by

  let a := 2 * B.m + 7
  let b := 2 ^ 35 * ((2 + 3) ^ 2 * (160 * (B.r * B.e)) * (B.m + 1))
  have mul_le : n * a * b ≤ E :=
    calc _ = 2 ^ 35 * 4000 * n * (B.r * B.e) * ((2 * B.m + 7) * (B.m + 1)) := by ring
      _ ≤ 2 ^ 47 * n * (B.r * B.e) * (2 * (B.m + 4) * (B.m + 4)) := by gcongr <;> omega
      _ ≤ E := by linarith
  have factor_le : (B.bound ^ a) ^ b ≤ 2 ^ E := by
    grw [bound_le, ← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right two_pos mul_le
  exact mul_le_mul (mod_cast factor_le) (pow_le_pow_right₀ (one_le_one_add_log_finrank F) degree_le)
    (by positivity) (by positivity)

variable {F} {R : OrderWithModulus F}

theorem inVanishingRange (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring) {H : ℝ}
    (large : B.threshold F ≤ H) (le_surplus : R.minkowskiThreshold ≤ H / B.sizeBound ^ 2 / 2) :
    InVanishingRange R B.widthBound 2 (B.m + 1) B.sizeBound 0 H where
  depth_pos := B.m.succ_pos
  mul_depth_le := calc 256 * (B.m + 1)
    _ ≤ B.bound ^ 2 := by nlinarith only [B.mul_le_bound, B.le_bound]
    _ ≤ _ := B.pow_mono
  width_mem.left := by linarith [mul_pos B.r_pos B.e_pos]
  width_mem.right := calc 160 * (B.r * B.e)
    _ ≤ B.bound ^ 2 := by nlinarith only [B.mul_le_bound, B.e_le, B.le_bound]
    _ ≤ _ := B.pow_mono
  coeffSize_nonneg := le_rfl
  degree_le := large

  exists_threshold := ⟨1, le_rfl, supplied, by
    grw [← large, zero_add, one_le_one_add_log_finrank F]
    exact B.pow_mul_le_threshold F (by lia)⟩
  minkowskiThreshold_le := le_surplus

section Disc

open Valuation

variable {B} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (AlgebraicClosure (ZMod p)) S] [CharP S p]

theorem ImitatesDifferential.mem_ball_wittDiscNorm {P : JetRing (AlgebraicClosure (ZMod p)) Unit (B.m + 1)}
    (hP : B.ImitatesDifferential P)
    (f : Chart B.r B.e) {v : Valuation S NNReal} {U : (WittVector p S)ˣ}
    {a w : WittVector p S} {s η : ℝ} (hs : 0 ≤ s)
    (size : ∀ l, v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) s (f.localInteger a U.val w l))
    (inverse : v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) η (U ^ (-f.k.val)).val) :
    P ∈ (v.wittDiscNorm (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) (-η)).ball (AlgebraicClosure (ZMod p))
      ((B.bound ^ 2 * s - f.poleExponent B.D B.j * log (v (U.val.coeff 0))) * p ^ B.m) := by

  set k := f.k.val
  set x := Nat.cast f.c + (U ^ k).val * w
  let φ := WittVector.map (p := p) (C : S →+* JetRing S Unit (B.m + 1))
  let V := v.polydiscNorm p (B.m + 1) fun _ : Unit ↦ -η
  let Z := genericWittPoint p S (B.m + 1) ()
  let U' := U.map φ.toMonoidHom
  let t := φ (U ^ (-k)).val * Z
  have move_le : V.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) s t := .mono
    ((inverse.map polydiscNorm_C).mul (wittSizeLE_genericWittPoint ())) (by simpa)
  have moved_size (l) :
      V.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) s (f.localInteger (φ a + t) U'.val (φ w + t) l) := by
    have const : V.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) s (φ (f.localInteger a U.val w l)) :=
      (size l).map polydiscNorm_C
    fin_cases l
    · exact const.add move_le

    all_goals simpa [Chart.localInteger, φ, U'] using const
  have point_eq : Nat.cast f.c + (U' ^ k).val * (φ w + t) = φ x + Z := by
    have cancel : φ (U ^ k).val * φ (U ^ (-k)).val = 1 := by simp [← map_mul]
    have power_eq : (U' ^ k).val = φ (U ^ k).val := by rw [← map_zpow, Units.coe_map]; rfl
    simp only [power_eq, x, t, map_add, map_mul, map_natCast]
    linear_combination Z * cancel

  have same : V (U'.val.coeff 0) = v (U.val.coeff 0) := by simp [V, U', φ]
  have value_mem : ghostComponent B.m (U' ^ f.poleExponent B.D B.j).val *
      WittJet.eval (AlgebraicClosure (ZMod p)) _ (fun _ ↦ φ x + Z) P ∈ V.ball (AlgebraicClosure (ZMod p)) (B.bound ^ 2 * s * p ^ B.m) :=
    point_eq ▸ hP.value_mem f V U' _ _ hs moved_size
  rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval, sub_mul, ← same]
  exact ghostComponent_zpow_mul_mem_ball_iff.1 value_mem

theorem wittSizeLE_zpow_neg (hp : B.r < p) (f : Chart B.r B.e) {v : Valuation S NNReal}
    {U : (WittVector p S)ˣ} {s : ℝ} (hs : 0 ≤ s)
    (power_le : v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) s (U.val ^ (f.i.val + 1))) :
    v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) (B.bound * (2 * s - log (v (U.val.coeff 0))))
      (U ^ (-f.k.val)).val := by

  set k := f.k.val
  set L := log (v (U.val.coeff 0))
  have L_le : L ≤ s := power_le.log_le_of_pow hs
  have not_dvd : ¬p ∣ f.i + 1 := Nat.not_dvd_of_pos_of_lt (by simp) (by linarith [f.i.2, B.e_le])
  have root : v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) (-k * L + B.m * (s - (f.i + 1) * L)) (U ^ (-k)).val := by
    simpa using power_le.zpow_of_pow not_dvd (-k)

  have ⟨lower, upper⟩ : (-k : ℝ) ≤ B.bound ∧ (k + B.m * (f.i + 1) : ℝ) ≤ B.bound :=
    mod_cast by grind [bound, Nat.mul_le_mul_left B.m f.i.2]
  refine root.mono ?_
  calc _ ≤ -k * s + (k + B.m * (f.i + 1)) * (s - L) := by linear_combination B.m * f.i * hs
    _ ≤ B.bound * s + B.bound * (s - L) := by gcongr
    _ = _ := by ring

theorem clearsPoles (hp : B.r < p) {P : JetRing (AlgebraicClosure (ZMod p)) Unit (B.m + 1)} (hP : B.ImitatesDifferential P)
    {σ : A →+* WittVector p (AlgebraicClosure (ZMod p))} {z : Fin 3 ⊕ Unit → WittVector p S}
    (isPoint : (B.atlas A).IsPoint (baseChange S σ) z)
    (v : Valuation S NNReal) {I} (low : WittJet.monomialWeight p I ≤ p ^ B.m) :
    (B.chartFamily A).ClearsPoles (B.m + 1) (B.sizeBound ^ 2) σ z v
      ((WittJet.translate _ (fun _ ↦ z (.inl 0)) (P ^ B.bound ^ 2)).coeff I) := by
  obtain ⟨x, y, u, rfl⟩ : ∃ x y u, z = point x y u :=
    ⟨z (.inl 0), z (.inl 1), .mkOfMulEqOne (z (.inl 2)) (z (.inr ())) (by simpa using isPoint ()),
      by simp [funext_iff, Fin.forall_fin_succ, Units.mkOfMulEqOne]⟩

  intro f _ _ s hs le
  let U := f.scale u
  let a := Nat.cast f.shifted * y
  let w := f.coordinate x u
  set k := f.k.val
  have x_eq : Nat.cast f.c + (U ^ k).val * w = x := by
    simp [U, w, k, Chart.coordinate, mul_left_comm _ (_ - _)]
  have size (l) : v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) s (f.localInteger a U.val w l) := by
    simpa using! (eval₂_coord _ x y u f l).subst (le l)

  let L := log (v (U.val.coeff 0))
  let η := B.bound * (2 * s - L)
  have power_le : v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) s (U.val ^ (f.i.val + 1)) := size 1
  have η_nonneg : 0 ≤ η := mul_nonneg (by simp) (by linarith [power_le.log_le_of_pow hs])
  have inverse : v.WittSizeLE (AlgebraicClosure (ZMod p)) (B.m + 1) η (U ^ (-k)).val := wittSizeLE_zpow_neg hp f hs power_le

  let ν := f.poleExponent B.D B.j
  let μ := (B.bound ^ 2 * s - ν * L) * p ^ B.m
  have disc : P ∈ (v.wittDiscNorm (fun _ ↦ x) (-η)).ball (AlgebraicClosure (ZMod p)) μ := by
    simpa only [k, x_eq] using hP.mem_ball_wittDiscNorm f hs size inverse
  let G := (WittJet.translate _ (fun _ ↦ x) (P ^ B.bound ^ 2)).coeff I
  have cauchy : G ∈ v.ball (AlgebraicClosure (ZMod p)) (B.bound ^ 2 * μ + p ^ B.m * η) := by
    refine ball_mono ?_ (mem_ball_wittDiscNorm.1 (pow_mem_ball disc (B.bound ^ 2)) I)
    grw [mul_neg, sub_neg_eq_add, low]
    simp

  let n : ℝ := B.bound ^ 2 * ν + B.bound

  have cancel := calc B.bound ^ 2 * μ + p ^ B.m * η + n * L * p ^ B.m
    _ = (B.bound ^ 4 + 2 * B.bound) * s * p ^ B.m := by ring
    _ ≤ B.sizeBound ^ 2 * s * p ^ B.m := by
        gcongr
        exact mod_cast B.pow_four_add_le_sizeBound.trans (Nat.le_self_pow two_ne_zero _)

  rw [eval₂_point_unitVarPow]
  refine ghostComponent_zpow_mul_mem_ball_iff.2 (ball_mono (le_sub_iff_add_le.2 ?_) cauchy)
  simpa [n] using cancel

end Disc

variable {B}
  (forms : ∀ (p : ℕ) [Fact p.Prime], B.r < p → ∃ P : JetRing (AlgebraicClosure (ZMod p)) Unit (B.m + 1),
    B.ImitatesDifferential P)

include forms in
open Valuation in

theorem coeff_zero_le_one (𝒯 : (B.atlas A).VanishingChain (B.m + 1) 2 (B.sizeBound ^ 2))
    (hp : B.sizeBound ^ 2 < 𝒯.p) {V} (hV : V ∈ 𝒯.T 1) :
    V.v ((𝒯.x (.inl 0)).coeff 0) ≤ 1 := by

  let k := B.sizeBound ^ 2
  let x := 𝒯.x (.inl 0)
  let N := B.bound ^ 3
  let κ := eliminationDegree (Fintype.card Unit * (B.m + 1)) N
  have N_pos : 0 < N := B.pow_mono (i := 0)
  have κ_lt : κ < k := B.eliminationDegree_lt
  have N_lt : N < k := (le_eliminationDegree (by simp) N).trans_lt κ_lt
  have r_lt : B.r < 𝒯.p := by grind [B.mul_le_bound, Nat.le_self_pow three_ne_zero B.bound]
  obtain ⟨P, hP⟩ := forms 𝒯.p r_lt
  let Q := P ^ B.bound ^ 2
  let θ := 𝒯.p ^ B.m

  have degree_le : Q ∈ totalWeightLE 𝒯.p (AlgebraicClosure (ZMod 𝒯.p)) _ (N * θ) := by
    have weight_le : B.bound ^ 2 * ((B.D + B.j) * θ) ≤ N * θ := by
      grw [show B.D + B.j ≤ B.bound by linarith [B.mul_le_bound], ← mul_assoc, ← pow_succ]
    exact weightLE_mono weight_le (SetLike.pow_mem_graded _ hP.degree)
  let coeff (I) := (WittJet.translate _ (fun _ ↦ x) Q).coeff I
  have coeff_degree (I) : coeff I ∈ valuesDegreeLE (B.m + 1) k 𝒯.x := by
    unfold coeff
    rw [coeff_translate]
    exact valuesDegreeLE_mono N_lt.le <| valuesWeightLE_comp_le (fun _ ↦ _)
      (Submodule.mem_map_of_mem (hasseDeriv_mem_totalWeightLE degree_le le_self_add))
  have decay (I) (low : WittJet.monomialWeight 𝒯.p I ≤ θ) : coeff I ∈ V.decayGE k :=
    (𝒯.cleared () 0 _ (coeff_degree I) fun V _ ↦ clearsPoles r_lt hP 𝒯.isPoint V.v low).1 V hV

  let h : ℝ := V.bound
  have size : V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) (B.m + 1) h x := V.le _
  have order : V.v.HasOrderAt (K := (AlgebraicClosure (ZMod 𝒯.p))) (fun _ ↦ x) θ (θ * (N * h - k * h)) Q := by
    have le : -(k * h) * θ ≤ θ * (N * h - k * h) := by
      linarith [show 0 ≤ θ * (N * h) by positivity]
    exact fun I low ↦ ball_mono (mod_cast le) (decay I low.out.le)
  obtain ⟨G, G_ne, -, eliminates⟩ :=
    jet_elimination N_pos (NeZero.pos θ) (pow_ne_zero _ hP.ne_zero) (κ_lt.trans hp) degree_le
  have value_mem : aeval (fun _ ↦ x.coeff 0) G ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) (κ * h - k * h) :=
    eliminates 𝒯.S V.v V.bound.coe_nonneg (by positivity) (fun _ ↦ size) order

  have loss_le : (κ + 1 : ℝ) ≤ k := mod_cast κ_lt
  have size_le : κ * h - k * h ≤ -h := by linear_combination h * loss_le
  exact le_one_of_aeval_mem_ball G_ne (size.coeff_zero_mem B.m.succ_pos)
    (ball_mono size_le value_mem)

include forms in

theorem mul_absLogHeight₁_lt (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring) {g : ℝ}
    (large : B.threshold F ≤ g) (le_surplus : 2 * R.minkowskiThreshold ≤ g) {z : Fin 3 ⊕ Unit → F}
    (gains : (B.atlas (𝓞 F)).HasLargeMultipliers R g g z) :
    B.bound * absLogHeight₁ (z (.inl 0)) < g := by

  let H : ℝ := B.sizeBound ^ 2 * g
  have one_le : (1 : ℝ) ≤ B.sizeBound ^ 2 := one_le_pow₀ (mod_cast B.pow_mono (i := 0))
  have le_H : g ≤ H := le_mul_of_one_le_left (by linarith [R.minkowskiThreshold_nonneg]) one_le
  have surplus_eq : H / B.sizeBound ^ 2 = g := mul_div_cancel_left₀ _ (by positivity)
  have range : InVanishingRange R B.widthBound 2 (B.m + 1) B.sizeBound 0 H :=
    B.inVanishingRange supplied (large.trans le_H) (by linarith)

  let μ : MvPolynomial (Fin 3 ⊕ Unit) (𝓞 F) := .X (.inl 0) ^ B.bound
  have μ_mem : μ ∈ smallPolysOver B.sizeBound (R.logHouseBall 0) _ :=
    smallPolysOver_mono B.bound_le_sizeBound subset_rfl (X_pow_mem_smallPolysOver ..)

  have no_pole (𝒯 : (B.atlas (𝓞 F)).VanishingChain (B.m + 1) 2 (B.sizeBound ^ 2))
      (hp : B.sizeBound ^ 2 < 𝒯.p) (V) (hV : V ∈ 𝒯.T 1) : V.v ((𝒯.value μ).coeff 0) ≤ 1 := by
    simpa [μ, ← WittVector.constantCoeff_apply] using
      pow_le_one' (coeff_zero_le_one forms 𝒯 hp hV) B.bound

  calc _ = affineAbsLogHeight fun _ : Fin 1 ↦ aeval z μ := by
        simp [μ, ← absLogHeight₁_eq_affineAbsLogHeight]
    _ < H / B.sizeBound ^ 2 := affineAbsLogHeight_lt range (B.sizeLE _) B.width_add_le
        (gains.mono le_H surplus_eq.le) (fun _ ↦ μ_mem) fun 𝒯 hp V hV _ ↦ no_pole 𝒯 hp V hV
    _ = g := surplus_eq

theorem hasLargeMultipliers {x y : F} {u : Fˣ} {f : Place F → Chart B.r B.e} {g : ℝ}
    (valid : ∀ v, (f v).IsValidAt R x y u v) (height_le : ∀ l, absLogHeight₁ (![x, y, u] l) ≤ g)
    (cost_le : B.bound * placeAverage (fun v ↦ (f v).poleExponent B.D B.j * (f v).order u v) ≤
      -(2 * g)) :
    (B.atlas (𝓞 F)).HasLargeMultipliers R g g (point x y u) := by
  have g_nonneg : 0 ≤ g := (absLogHeight₁_nonneg _).trans (height_le 0)
  let o (v : Place F) := (f v).order u v
  let ν (v : Place F) := (f v).poleExponent B.D B.j

  have o_le (v : Place F) : o v ≤ log⁺ (v.abs u⁻¹.val) := by
    cases eq : (f v).scaled <;> simp [o, Chart.order, Chart.scale, eq, posLog_def]
  have finite : o.HasFiniteSupport := Chart.hasFiniteSupport_order f u
  have mean_le : placeAverage o ≤ g := by
    grw [placeAverage_mono o_le finite (Place.hasFiniteSupport_log_abs u⁻¹.val).posLog, ← absLogHeight₁_eq_placeAverage, ← height_le 2]
    simp

  let μ (v) := aeval (point x y u) ((B.chartFamily (𝓞 F)).multiplier (f v))
  have μ_eq (v) : μ v = ((f v).scale u ^ (B.bound ^ 2 * ν v + B.bound : ℤ)).val :=
    eval₂_point_unitVarPow ..
  have log_eq (v : Place F) : log (v.abs (μ v)) = -B.bound * (B.bound * (ν v * o v) + o v) := by
    simp [μ_eq, o, Chart.order, log_zpow]
    ring

  have le_mean : 0 + g ≤ placeAverage fun v ↦ log (v.abs (μ v)) := by
    have one_le : (1 : ℝ) ≤ B.bound := mod_cast by linarith [B.le_bound]
    rw [funext log_eq, placeAverage_const_mul, placeAverage_add, placeAverage_const_mul]
    linear_combination (B.bound : ℝ) * (cost_le + mean_le) + g * one_le
  have near (v l) : R.IsNear 0 (aeval (point x y u) ((B.chartFamily (𝓞 F)).coord (f v) l)) v := by
    rw [aeval_def, eval₂_coord]
    exact valid v l
  exact
    { isPoint := by simp [IsPoint]
      height_le
      abs_coordWeight_le := by simp [g_nonneg]
      abs_γ_le := by simp [g_nonneg]
      exists_chart _ := ⟨f, near, fun v ↦ (μ_eq v).trans_ne (Units.ne_zero _), le_mean⟩ }

include forms in

theorem mul_absLogHeight₁_lt_mul_logRadical_add (j_lt : B.j < B.D)
    (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring)
    {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (large : B.threshold F ≤ absLogHeight₁ x)
    (discr_le : (log (rootDiscr F) + placeAverage R.modulusSize) / B.e ≤
      3 * (absLogHeight₁ x / B.r)) :
    (B.D - B.j) * absLogHeight₁ x < B.D *
      (logRadical x + placeAverage (differentialOrder R.modulusSize) +
        96 * (absLogHeight₁ x / B.r)) := by

  set h := absLogHeight₁ x
  set ρ := h / B.r
  set rad := logRadical x + placeAverage (differentialOrder R.modulusSize)
  by_contra! excess : B.D * (rad + 96 * ρ) ≤ (B.D - B.j) * h
  set φ := R.minkowskiThreshold
  set L := 1 + log (finrank ℚ F)
  have h_nonneg : 0 ≤ h := absLogHeight₁_nonneg x
  have r_pos : (0 : ℝ) < B.r := mod_cast B.r_pos
  have h_eq : B.r * ρ = h := mul_div_cancel₀ h r_pos.ne'
  have r_le : (64 * B.r : ℝ) ≤ B.bound := mod_cast by linarith [B.mul_le_bound]

  have one_le : 1 ≤ L := one_le_one_add_log_finrank F
  have degree_le : 64 * L ≤ ρ := (le_div_iff₀ r_pos).2 <|
    calc 64 * L * B.r ≤ B.sizeBound ^ 1 * L := by
          grw [mul_right_comm, r_le, B.bound_le_sizeBound, pow_one]
      _ ≤ h := large.trans' <|
          B.pow_mul_le_threshold F (Nat.succ_le_of_lt (by positivity [B.e_pos, B.r_pos]))
  have ρ_le : ρ ≤ h := div_le_self h_nonneg (mod_cast B.r_pos)
  have φ_le : φ ≤ 4 * h :=
    calc φ = 8 * L + (log (rootDiscr F) + placeAverage R.modulusSize) := add_assoc ..
      _ ≤ 8 * L + B.r * (3 * ρ) := by grw [(div_le_iff₀' (mod_cast B.e_pos)).1 discr_le, B.e_le]
      _ ≤ 4 * h := by linarith [degree_le, ρ_le, h_eq]
  obtain ⟨y, u, f, height_le, valid, cost_le⟩ := Chart.exists_isValidAt_placeAverage_le
    (R := R) (D := B.D) (j := B.j) B.e_pos B.e_le hx₀ hx₁
  replace height_le (l) : absLogHeight₁ (![x, y, u] l) ≤ 64 * h :=
    (height_le l).trans (by linarith [φ_le, degree_le, ρ_le])
  have error_le : 3 * ρ + placeAverage R.modulusSize / B.e + 3 ≤ 8 * ρ := by
    grw [← log_rootDiscr_nonneg F, zero_add] at discr_le
    linarith [degree_le]

  have j_le : (B.j + 1 : ℝ) ≤ B.D := mod_cast j_lt
  have mean_le := calc placeAverage (fun v ↦ (f v).poleExponent B.D B.j * (f v).order u v)
    _ ≤ B.D * rad - (B.D - B.j) * h + 6 * (B.D + B.j) * (8 * ρ) := by grw [cost_le, error_le]
    _ ≤ -(48 * (B.D - B.j) * ρ) := by linarith [excess]
    _ ≤ -(2 * ρ) := by
        gcongr
        linarith

  have gain : 64 * h ≤ B.bound * ρ := by grw [← r_le, mul_assoc, h_eq]
  have gains : (B.atlas (𝓞 F)).HasLargeMultipliers R (64 * h) (64 * h) (point x y u) :=
    hasLargeMultipliers valid height_le (by linear_combination (B.bound : ℝ) * mean_le + 2 * gain)
  have lt : B.bound * h < 64 * h :=
    mul_absLogHeight₁_lt forms supplied (by linarith) (by linarith) gains
  exact lt.not_ge (mul_le_mul_of_nonneg_right (mod_cast B.le_bound) h_nonneg)

end FormBounds

end Abc
