import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S54Centre
import Conjectures.PaperProblems.SerreTorsionUniform.S56OrderApproximation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Abc/Chart.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Function Real NumberField WittVanishing OrderWithModulus

noncomputable section

namespace Abc

variable {F : Type} [Field F] [NumberField F] {r D j : ℕ} {x : F}

structure Chart (r e : ℕ) where

  c : Fin 2

  k : Set.Icc (-r : ℤ) r

  i : Fin e

  scaled : Bool

  shifted : Fin 2

def chartEquiv (r e : ℕ) : (Fin 2 × Set.Icc (-r : ℤ) r × Fin e × Bool × Fin 2) ≃ Chart r e where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  invFun f := (f.c, f.k, f.i, f.scaled, f.shifted)
  left_inv _ := rfl
  right_inv _ := rfl

instance {r e : ℕ} : Fintype (Chart r e) := .ofEquiv _ (chartEquiv r e)

namespace Chart

variable {e : ℕ} (f : Chart r e)

section Ring

variable {A : Type} [CommRing A] (x : A)

def scale (u : Aˣ) : Aˣ := bif f.scaled then u else 1

def coordinate (u : Aˣ) : A := (x - (f.c : ℕ)) * (f.scale u ^ (-f.k.val)).val

def localInteger (a U w : A) : Fin 4 → A :=
  ![a, U ^ (f.i.val + 1), U ^ f.i.val * (w - a), (w - a) ^ (f.i.val + 1)]

end Ring

def poleExponent (D j : ℕ) : ℤ :=
  WittJet.poleOrder (D * (f.i + min f.k.val.natAbs 1)) D (D + j) fun _ : Unit ↦ f.k

abbrev order (u : Fˣ) (v : Place F) : ℝ := -log (v.abs (f.scale u).val)

def IsValidAt (R : OrderWithModulus F) (x y : F) (u : Fˣ) (v : Place F) : Prop :=
  ∀ l, R.IsNear 0 (f.localInteger (f.shifted.val * y) (f.scale u).val (f.coordinate x u) l) v

variable {R : OrderWithModulus F} {u : Fˣ}

theorem hasFiniteSupport_order (f : Place F → Chart r e) (u : Fˣ) :
    HasFiniteSupport fun v ↦ (f v).order u v :=
  (hasFiniteSupport_log_abs_apply (fun g : Chart r e ↦ (g.scale u).val) f).neg

theorem abs_coordinate_le {v : Place F} (hc : orderAtCentre x v = -log (v.abs (x - (f.c : ℕ)))) :
    v.abs (f.coordinate x u) ≤ exp (-(orderAtCentre x v - f.k.val * f.order u v)) := by
  grw [neg_sub, coordinate, map_mul, le_exp_log (v.abs (x - _)), hc,
    sub_neg_eq_add, exp_add, mul_comm]
  simp [← log_zpow, exp_neg, exp_log, zpow_pos]

theorem isValidAt_of_abs_le {y : F} {v : Place F}
    (le : R.modulusSize v ≤ (f.i.val + 1) * f.order u v) (near : R.IsNear 0 (f.shifted.val * y) v)
    (b_le : v.abs (f.coordinate x u - f.shifted.val * y) ≤
      exp (-min (f.order u v) (R.modulusSize v))) : f.IsValidAt R x y u v := by

  set κ := min (f.order u v) (R.modulusSize v)
  have scale_le : v.abs (f.scale u).val ≤ exp (-κ) := by
    grw [show κ ≤ f.order u v from min_le_left .., neg_neg, ← le_exp_log]
  have le_mul : R.modulusSize v ≤ (f.i.val + 1) * κ := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min le (le_mul_of_one_le_left (R.modulusSize_nonneg v) (by simp))
  have form {a b : F} (ha : v.abs a ≤ exp (-κ)) (hb : v.abs b ≤ exp (-κ)) :
      R.IsNear 0 (a ^ f.i.val * b) v := .of_abs_le <|
    calc _ ≤ exp (-κ) ^ (f.i.val + 1) := by grw [map_mul, map_pow, ha, hb, pow_succ]
      _ ≤ _ := by simpa [← exp_nat_mul] using le_mul

  intro l
  rw [localInteger, pow_succ, pow_succ]
  fin_cases l
  · exact near
  · exact form scale_le scale_le
  · exact form scale_le b_le
  · exact form b_le b_le

theorem poleExponent_mul_le (v : Place F) {s η : ℝ} (hs : s ∈ Set.Icc 0 (v.valueGroupStep + η))
    (rest : orderAtCentre x v - f.k.val * s ∈ Set.Icc 0 η) :
    f.poleExponent D j * s ≤ D * (f.i.val * s - differentialOrder (orderAtCentre x) v) +
      j * log⁺ (v.abs x) + 2 * (D + j) * η := by

  set ℓ := orderAtCentre x v
  set t := f.k.val * s
  set ω := differentialOrder (orderAtCentre x) v
  have simple_le : min |t| s ≤ ℓ - ω + η := by
    rw [show ℓ - ω = min |ℓ| v.valueGroupStep from sub_sub_cancel .., ← min_add_add_right]
    exact min_le_min (by grind) hs.2
  have le_order : D * ℓ - j * log⁺ (v.abs x) ≤ min (D * ℓ) ((D + j) * ℓ) :=
    le_min (sub_le_self _ (by positivity [posLog_nonneg (x := v.abs x)]))
      (by linear_combination (j : ℝ) * neg_orderAtCentre_le x v)
  calc f.poleExponent D j * s
      ≤ D * (f.i.val * s + min |t| s) + ((D + j) * η - min (D * ℓ) ((D + j) * ℓ)) := by

        grw [poleExponent, WittJet.poleOrder_mul_le_add_sum le_self_add hs.1 fun _ ↦ rest]
        simp [t, add_mul, mul_assoc, min_mul_of_nonneg, abs_of_nonneg, hs.1]
    _ ≤ D * (f.i.val * s + (ℓ - ω + η)) + ((D + j) * η - (D * ℓ - j * log⁺ (v.abs x))) := by gcongr
    _ ≤ _ := by linear_combination (j : ℝ) * rest.1.trans rest.2

theorem exists_orderAtCentre_sub_mul_mem_Icc {v : Place F} {s η : ℝ} (hη : 0 ≤ η)
    (s_mem : s ∈ v.valueGroup) (hs : s ∈ Set.Icc 0 (v.valueGroupStep + η))
    (le : |orderAtCentre x v| + R.modulusSize v ≤ r * s) :
    ∃ k : Set.Icc (-r : ℤ) r, orderAtCentre x v - k.val * s ∈ Set.Icc 0 (3 * η) ∧
      (v.valueGroupStep < s → min s (R.modulusSize v) ≤ orderAtCentre x v - k.val * s) := by
  set ℓ := orderAtCentre x v
  set d := R.modulusSize v
  have d_nonneg : 0 ≤ d := R.modulusSize_nonneg v
  obtain rfl | s_pos := hs.1.eq_or_lt
  ·
    have ℓ_eq : ℓ = 0 := abs_nonpos_iff.1 (by linarith)
    exact ⟨⟨0, by simp⟩, by simpa [ℓ_eq]⟩

  let t := s - v.valueGroupStep
  let κ := min (2 * t) d
  have t_mem : t ∈ v.valueGroup := sub_mem s_mem v.valueGroupStep_mem
  have κ_mem : κ ∈ v.valueGroup :=
    min_rec' (· ∈ v.valueGroup) (v.natCast_mul_mem t_mem 2) (R.modulusSize_mem v)
  have κ_nonneg : 0 ≤ κ := le_min (by linarith [v.valueGroupStep_le s_mem s_pos]) d_nonneg
  have abs_le : |ℓ - κ| ≤ r * s := by
    grw [abs_sub, abs_of_nonneg κ_nonneg, show κ ≤ d from min_le_right .., le]
  obtain ⟨k, (lower : 0 ≤ ℓ - κ - k.val * s), (upper : ℓ - κ - k.val * s ≤ t)⟩ :=
    v.exists_sub_mul_mem_Icc (sub_mem (by simp [ℓ]) κ_mem) s_mem s_pos abs_le
  refine ⟨k, ⟨by linarith, by linarith [show κ ≤ 2 * t from min_le_left .., hs.2]⟩, fun σ_lt ↦ ?_⟩

  have s_le : s ≤ 2 * t := by linarith [v.valueGroupStep_le t_mem (sub_pos.2 σ_lt)]
  linarith [show min s d ≤ κ from min_le_min_right d s_le]

theorem exists_mul_le_differentialOrder {v : Place F} {s : ℝ} (he : 0 < e)
    (s_mem : s ∈ v.valueGroup) (le : R.modulusSize v ≤ e * s) :
    ∃ i : Fin e, i.val * s ≤ differentialOrder R.modulusSize v ∧
      R.modulusSize v ≤ (i.val + 1) * s := by

  induction e, he using Nat.le_induction with
  | base => simpa using ⟨differentialOrder_nonneg (R.modulusSize_nonneg v), by simpa using le⟩
  | succ e _ ih =>
    obtain mem | lt := le_or_gt (R.modulusSize v) (e * s)
    · obtain ⟨i, hi⟩ := ih mem
      exact ⟨i.castSucc, hi⟩

    refine ⟨.last e, ?_, mod_cast le⟩
    exact (v.le_sub_valueGroupStep (v.natCast_mul_mem s_mem e) (R.modulusSize_mem v) lt).trans
      (sub_le_sub_left (min_le_right ..) _)

theorem exists_isNear_and_abs_sub_le {v : Place F} {w : F} {s : ℝ} (integral : v.abs w ≤ 1)
    (divisible : v.valueGroupStep < s → v.abs w ≤ exp (-min s (R.modulusSize v))) :
    ∃ shifted : Fin 2, ∀ y ∈ R.toSubring, (R.modulusSize v ≠ 0 → v.abs (w - y) < 1) →
      R.IsNear 0 (shifted.val * y) v ∧
        v.abs (w - shifted.val * y) ≤ exp (-min s (R.modulusSize v)) := by
  set d := R.modulusSize v
  by_cases small : v.abs w ≤ exp (-min s d)
  ·
    exact ⟨0, fun y _ _ ↦ ⟨.of_abs_le (by simp [exp_nonneg]), by simpa using small⟩⟩

  have d_ne : d ≠ 0 := fun d_eq ↦ small (integral.trans (by simp [d_eq]))
  have s_le : s ≤ v.valueGroupStep := not_lt.1 (mt divisible small)
  refine ⟨1, fun y hy near ↦ ⟨?_, ?_⟩⟩
  ·
    obtain _ | v := v
    · exact absurd rfl d_ne
    · exact ⟨y, hy, by simp [exp_nonneg]⟩
  ·
    grw [show min s d ≤ s from min_le_left .., s_le]
    simpa using v.abs_le_exp_neg_valueGroupStep (near d_ne)

theorem exists_isValidAt_poleExponent_mul_order_le (v : Place F) {q : ℝ} (hq : 0 ≤ q) (he : 0 < e)
    (add_le : |orderAtCentre x v| + R.modulusSize v ≤ r * q) (le_mul : R.modulusSize v ≤ e * q)
    (rounded : q ≠ 0 → -log (v.abs u) - q ∈ Set.Ioc 0 (v.valueGroupStep + v.arch)) :
    ∃ f : Chart r e, v.abs (f.coordinate x u) ≤ 1 ∧
      (∀ y ∈ R.toSubring, (R.modulusSize v ≠ 0 → v.abs (f.coordinate x u - y) < 1) →
        f.IsValidAt R x y u v) ∧
      f.poleExponent D j * f.order u v ≤
        D * (differentialOrder R.modulusSize v - differentialOrder (orderAtCentre x) v) +
          j * log⁺ (v.abs x) + 6 * (D + j) * (q + v.arch) := by

  set ℓ := orderAtCentre x v
  set d := R.modulusSize v
  set σ := v.valueGroupStep
  set δ := differentialOrder R.modulusSize v
  set ω := differentialOrder (orderAtCentre x) v
  set η := q + v.arch
  have η_nonneg : 0 ≤ η := by positivity
  obtain ⟨c, hc⟩ := exists_orderAtCentre_eq x v

  let scaled := decide (q ≠ 0)
  let s := -log (v.abs (bif scaled then u else 1).val)
  have ⟨q_le, s_le⟩ : q ≤ s ∧ s ≤ σ + η := by
    by_cases zero : q = 0
    · simpa [s, scaled, zero] using add_nonneg v.valueGroupStep_nonneg η_nonneg
    · have s_eq : s = -log (v.abs u) := by simp [s, scaled, zero]
      constructor <;> linarith [(rounded zero).1, (rounded zero).2]
  have s_mem : s ∈ v.valueGroup := by simp [s]
  obtain ⟨k, rest : ℓ - k.val * s ∈ Set.Icc 0 (3 * η), min_le⟩ :=
    exists_orderAtCentre_sub_mul_mem_Icc η_nonneg s_mem ⟨hq.trans q_le, s_le⟩
      (add_le.trans (by gcongr))
  obtain ⟨i, i_le : i.val * s ≤ δ, power_le : d ≤ (i.val + 1) * s⟩ :=
    exists_mul_le_differentialOrder he s_mem (le_mul.trans (by gcongr))
  let f : Chart r e := { c, k, i, scaled, shifted := 0 }
  have w_le : v.abs (f.coordinate x u) ≤ exp (-(ℓ - k.val * s)) := f.abs_coordinate_le hc
  have integral : v.abs (f.coordinate x u) ≤ 1 := w_le.trans (by simpa using rest.1)
  have divisible (lt : σ < s) : v.abs (f.coordinate x u) ≤ exp (-min s d) := by
    grw [w_le, min_le lt]

  obtain ⟨shifted, splits⟩ := exists_isNear_and_abs_sub_le integral divisible
  refine ⟨{ f with shifted }, integral, fun y hy near ↦ ?_, ?_⟩
  ·
    obtain ⟨a_near, b_le⟩ := splits y hy near
    exact isValidAt_of_abs_le _ power_le a_near b_le

  calc f.poleExponent D j * s
      ≤ D * (i.val * s - ω) + j * log⁺ (v.abs x) + 2 * (D + j) * (3 * η) :=
        f.poleExponent_mul_le v ⟨hq.trans q_le, by linarith⟩ rest
    _ ≤ D * (δ - ω) + j * log⁺ (v.abs x) + 2 * (D + j) * (3 * η) := by gcongr
    _ = _ := by ring

theorem exists_isValidAt_placeAverage_le (he : 0 < e) (e_le : e ≤ r) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    ∃ (y : F) (u : Fˣ) (f : Place F → Chart r e),
      (∀ l, absLogHeight₁ (![x, y, u] l) ≤ 18 * absLogHeight₁ x + 10 * R.minkowskiThreshold + 6) ∧
      (∀ v, (f v).IsValidAt R x y u v) ∧
      placeAverage (fun v ↦ (f v).poleExponent D j * (f v).order u v) ≤
        D * (logRadical x + placeAverage (differentialOrder R.modulusSize)) -
          (D - j) * absLogHeight₁ x +
          6 * (D + j) * (3 * (absLogHeight₁ x / r) + placeAverage R.modulusSize / e + 3) := by

  set h := absLogHeight₁ x
  set φ := R.minkowskiThreshold
  set ℓ := orderAtCentre x
  set d := R.modulusSize
  set δ := differentialOrder d
  have hr : 0 < r := he.trans_le e_le
  have d_nonneg (v) : 0 ≤ d v := R.modulusSize_nonneg v
  have h_nonneg : 0 ≤ h := absLogHeight₁_nonneg x
  have φ_nonneg : 0 ≤ φ := R.minkowskiThreshold_nonneg
  let q (v) := (r : ℝ)⁻¹ * |ℓ v| + (e : ℝ)⁻¹ * d v
  have finℓ : HasFiniteSupport ℓ := hasFiniteSupport_orderAtCentre x
  have finabs : HasFiniteSupport (fun v => |ℓ v|) := finℓ.abs
  have find : HasFiniteSupport d := R.hasFiniteSupport_modulusSize
  have finr : HasFiniteSupport (fun v => (r : ℝ)⁻¹ * |ℓ v|) := finabs.mul_right _
  have fine : HasFiniteSupport (fun v => (e : ℝ)⁻¹ * d v) := find.mul_right _
  have finq : HasFiniteSupport q := finr.add fine
  have ℓ_mean : placeAverage (|ℓ ·|) ≤ 3 * h + 1 := placeAverage_abs_orderAtCentre_le hx₀ hx₁
  have mean_le : placeAverage q ≤ 3 * (h / r) + placeAverage d / e + 1 :=
    calc _ ≤ (r : ℝ)⁻¹ * (3 * h + 1) + (e : ℝ)⁻¹ * placeAverage d := by
          grw [placeAverage_add finr fine, placeAverage_const_mul, placeAverage_const_mul, ℓ_mean]
      _ ≤ _ := by linear_combination Nat.cast_inv_le_one (α := ℝ) r

  have q_mem (v) : q v ∈ Set.Icc 0 (|ℓ v| + d v) := by
    refine ⟨by positivity [d_nonneg v], add_le_add ?_ ?_⟩ <;>
      exact mul_le_of_le_one_left (by positivity [d_nonneg v]) (Nat.cast_inv_le_one _)
  obtain ⟨u, height_u, rounded⟩ : ∃ u : Fˣ,
      absLogHeight₁ u.val ≤ 6 * placeAverage (fun v ↦ |ℓ v| + d v) + 10 * logDegreeRootDiscr F ∧
      ∀ v, q v ≠ 0 → -log (v.abs u) - q v ∈ Set.Ioc 0 (v.valueGroupStep + v.arch) :=
    exists_forall_neg_log_abs_sub_mem_Ioc (finabs.add find)
      (fun v ↦ add_mem (by simp [ℓ]) (R.modulusSize_mem v)) q_mem
  replace height_u : absLogHeight₁ u.val ≤ 18 * h + 10 * φ + 6 := by
    grw [height_u, placeAverage_add finabs find, ℓ_mean]
    linarith [show φ = logDegreeRootDiscr F + placeAverage d from rfl, placeAverage_nonneg d_nonneg]

  have add_le (v) : |ℓ v| + d v ≤ r * q v := by
    have d_nonneg := d_nonneg v
    rw [← inv_mul_le_iff₀ (by positivity), mul_add]
    unfold q
    gcongr
  have le_mul (v) : d v ≤ e * q v :=
    (inv_mul_le_iff₀ (by positivity)).1 (le_add_of_nonneg_left (by positivity))
  choose f integral valid pole_le using fun v ↦
    exists_isValidAt_poleExponent_mul_order_le v (q_mem v).1 he (add_le v) (le_mul v) (rounded v)
  obtain ⟨y, ⟨mem, house_le⟩, near⟩ : ∃ y ∈ R.logHouseBall φ,
      ∀ v, d v ≠ 0 → v.abs ((f v).coordinate x u - y) < 1 :=
    R.exists_mem_logHouseBall_abs_sub_lt_one integral
  have height_y : absLogHeight₁ (y : F) ≤ φ :=
    absLogHeight₁_le_of_house_le y.isIntegral_coe φ_nonneg house_le
  have heights (l) : absLogHeight₁ (![x, y, u] l) ≤ 18 * h + 10 * φ + 6 := by
    fin_cases l
    · exact show h ≤ _ by linarith
    · exact height_y.trans (by linarith)
    · exact height_u
  refine ⟨y, u, f, heights, fun v ↦ valid v y mem (near v), ?_⟩

  have finite_order := hasFiniteSupport_order f u
  let ω := differentialOrder ℓ
  have fd : HasFiniteSupport δ := hasFiniteSupport_differentialOrder find
  have fw : HasFiniteSupport ω := hasFiniteSupport_differentialOrder finℓ
  have fa := Place.hasFiniteSupport_arch (K := F)
  have fx : HasFiniteSupport (fun v => (D : ℝ) * (δ v - ω v)) := (fd.sub fw).mul_right _
  have fy : HasFiniteSupport (fun v : Place F => (j : ℝ) * log⁺ (v.abs x)) :=
    (Place.hasFiniteSupport_log_abs x).posLog.mul_right _
  have fz : HasFiniteSupport (fun v => 6 * ((D : ℝ) + j) * (q v + v.arch)) :=
    (finq.add fa).mul_right _
  have fxy : HasFiniteSupport (fun v => (D : ℝ) * (δ v - ω v) + j * log⁺ (v.abs x)) := fx.add fy
  calc placeAverage (fun v ↦ (f v).poleExponent D j * (f v).order u v)
      ≤ placeAverage fun v ↦
          D * (δ v - ω v) + j * log⁺ (v.abs x) + 6 * (D + j) * (q v + v.arch) :=
        placeAverage_mono pole_le (finite_order.mul_right _) (fxy.add fz)
    _ = D * (placeAverage δ - placeAverage ω) + j * h + 6 * (D + j) * (placeAverage q + 1) := by

        rw [placeAverage_add fxy fz, placeAverage_add fx fy, placeAverage_const_mul, placeAverage_const_mul,
          placeAverage_const_mul, placeAverage_sub fd fw, placeAverage_add finq fa, placeAverage_arch,
          ← absLogHeight₁_eq_placeAverage]
    _ ≤ D * (placeAverage δ - (h - logRadical x - 1)) + j * h +
          6 * (D + j) * (3 * (h / r) + placeAverage d / e + 1 + 1) := by
        grw [mean_le, le_placeAverage_differentialOrder hx₀ hx₁]
    _ ≤ _ := by linarith [D.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]

end Chart

end Abc
