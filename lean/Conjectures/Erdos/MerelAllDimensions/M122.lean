import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M072
import Conjectures.Erdos.MerelAllDimensions.M120

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Vojta.TangentVectors.ChartAtPlace
section
open MvPolynomial NumberField Real Fintype Function
noncomputable section
namespace LogTangent
variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {r : ℕ} {q : ℕ+} {z : κ → F}
  {w : Place F} {u : Fˣ} {χ : MonomialChart κ r}
variable (q z w u χ) in
structure IsChartAt : Prop where
  sheared_eq : χ.sheared = decide (w.abs q < 1)
  moving_iff : χ.moving ↔ w ∈ polarPlaces r q z
  rest_mem : ∀ l, coordinateOrder q z w l - χ.e l * -log (w.abs (χ.scale u)) ∈
    Set.Icc 0 (2 * (localSize q z w / r))
  order_mem : -log (w.abs (χ.scale u)) ∈
    Set.Icc (poleSize r q z w) (poleSize r q z w + 2 * (localSize q z w / r))
  exponent_eq : w ∈ polarPlaces r q z → ∀ l, χ.e l = w.ord (z l)
theorem valueGroupStep_add_le (hr : 0 < r) (hq : ∃ b, q = b ^ r) (large : r ≤ log q)
    (pos : 0 < localSize q z w) :
    w.valueGroupStep + w.arch ≤ poleSize r q z w + localSize q z w / r := by
  by_cases polar : w ∈ polarPlaces r q z
  ·
    obtain ⟨v, rfl⟩ := polar.1
    simpa [polar] using by positivity
  rw [poleSize, Set.indicator_of_notMem polar, zero_add, le_div_iff₀' (mod_cast hr)]
  have log_le : |log (w.abs q)| ≤ localSize q z w := abs_log_le_torusLocalHeight _ w none
  obtain v | v := w
  ·
    grw [← log_le, ← le_abs_self]
    simpa using large
  by_cases unit : (Place.finite v).abs q = 1
  ·
    simpa [polarPlaces, unit, pos] using polar
  obtain ⟨b, hq⟩ := hq
  have step_le : (Place.finite v).valueGroupStep ≤ |log ((Place.finite v).abs b)| :=
    Place.valueGroupStep_le_abs_log _ (by simp) (mt (by simp +contextual [hq]) unit)
  grw [← log_le, step_le]
  simp [hq]
variable (z) in
theorem exists_forall_isChartAt (hr : 0 < r) (hq : ∃ b, q = b ^ r) (large : r ≤ log q) :
    ∃ u : Fˣ, absLogHeight₁ u.val ≤ 6 * placeAverage (localSize q z) + 10 * logDegreeRootDiscr F ∧
      ∀ w, ∃ χ : MonomialChart κ r, IsChartAt q z w u χ := by
  classical
  have share_mem (w) : localSize q z w / r ∈ Set.Icc 0 (localSize q z w) :=
    have nonneg : 0 ≤ localSize q z w := torusLocalHeight_nonneg ..
    ⟨by positivity, div_le_self nonneg (mod_cast hr)⟩
  obtain ⟨u, height_le, order⟩ := exists_forall_neg_log_abs_sub_mem_Ioc (r := localSize q z)
    (hasFiniteSupport_torusLocalHeight _) (fun _ ↦ localSize_mem) share_mem
  refine ⟨u, height_le, fun w ↦ ?_⟩
  obtain zero | pos : 0 = localSize q z w ∨ _ := (torusLocalHeight_nonneg ..).eq_or_lt
  ·
    have order_eq (l) : coordinateOrder q z w l = 0 :=
      abs_nonpos_iff.1 ((abs_coordinateOrder_le l).trans_eq zero.symm)
    refine ⟨{ sheared := w.abs q < 1, scaled := false, moving := false, e _ := ⟨0, by simp⟩ }, ?_⟩
    constructor <;> simp [MonomialChart.scale, polarPlaces, order_eq, ← zero]
  let y := -log (w.abs u)
  let share := localSize q z w / r
  set step := w.valueGroupStep
  have share_pos : 0 < share := by positivity
  obtain ⟨lower, upper⟩ : y - share ∈ Set.Ioc 0 (step + w.arch) := order w share_pos.ne'
  have y_mem : y ∈ w.valueGroup := by simp [y]
  have y_pos : 0 < y := by linarith
  have size_le : localSize q z w ≤ r * y := (div_le_iff₀' (mod_cast hr)).1 (sub_pos.1 lower).le
  choose e rest using fun l ↦ w.exists_sub_mul_mem_Icc (coordinateOrder_mem l) y_mem y_pos
    ((abs_coordinateOrder_le l).trans size_le)
  have pole_le : poleSize r q z w ≤ step := poleSize_le_valueGroupStep
  have step_le : step ≤ y := w.valueGroupStep_le y_mem y_pos
  have error_le : step + w.arch ≤ poleSize r q z w + share :=
    valueGroupStep_add_le hr hq large pos
  refine ⟨{ sheared := w.abs q < 1, scaled := true, moving := w ∈ polarPlaces r q z, e },
    { sheared_eq := rfl
      moving_iff := by simp
      rest_mem l := Set.Icc_subset_Icc_right (by linarith) (rest l)
      order_mem := show y ∈ _ from ⟨pole_le.trans step_le, by linarith⟩
      exponent_eq polar l := ?_ }⟩
  obtain ⟨⟨v, rfl⟩, unit, -, lt⟩ := polar
  have share_lt : share < step := (div_lt_iff₀' (mod_cast hr)).2 lt
  have y_lt : y < step + step := by linarith [show y - share ≤ step by simpa using upper]
  have y_eq : y = step := by
    linarith [Place.le_sub_valueGroupStep _ y_mem (by simp [step, add_mem]) y_lt]
  have order_eq : coordinateOrder q z (.finite v) l = v.ord (z l) * step := by
    by_cases zero : z l = 0 <;>
      simp [coordinateOrder, zero, unit, Place.log_abs_finite v (z l), step]
  symm
  simpa [order_eq, y_eq, step, sub_eq_zero, (Place.valueGroupStep_finite_pos v).ne'] using! rest l
theorem IsChartAt.abs_zpow_mul_le (chart : IsChartAt q z w u χ) {l : κ} {a : F} {c : ℝ}
    (le : w.abs a ≤ exp c * exp (-coordinateOrder q z w l)) :
    w.abs ((χ.scale u).val ^ (-χ.e l : ℤ) * a) ≤ exp c := by
  grw [map_mul, le, le_exp_log (w.abs (_ ^ _)), map_zpow₀, log_zpow, ← exp_add, ← exp_add,
    exp_le_exp]
  push_cast
  linarith [(chart.rest_mem l).1]
theorem IsChartAt.abs_scale_le (chart : IsChartAt q z w u χ) :
    w.abs (χ.scale u) ≤ exp (-poleSize r q z w) :=
  le_exp_of_log_le (by linarith [chart.order_mem.1])
variable {P : ShortTangentParameters κ} {χ : MonomialChart κ P.exponentBound}
theorem IsChartAt.mul_localLogCovolume_le (chart : IsChartAt q z w u χ)
    (coprime : ∀ l, IsPrimeTo (z l) q) :
    P.M * localLogCovolume P.exponentBound q z w ≤
      log (w.abs ((χ.scale u).val ^ (P.degreeUnit + P.poleOrder χ.sheared (χ.e ·) : ℤ))) +
        (card κ + 1) * ((2 * P.degreeGap + 2) * P.degreeUnit) * localSize q z w := by
  set σ := localSize q z w
  set M' := P.degree χ.sheared
  set η := 2 * (σ / P.exponentBound)
  set o := coordinateOrder q z w
  set pole := poleSize P.exponentBound q z w
  set error := (2 * P.degreeGap + 2) * P.degreeUnit * σ
  obtain ⟨pole_nonneg, pole_le⟩ : pole ∈ Set.Icc 0 σ := poleSize_mem_Icc
  have size_nonneg : 0 ≤ σ := pole_nonneg.trans pole_le
  have rounding : M' * η ≤ 2 * P.degreeUnit * σ := by
    grw [show M' ≤ _ from P.degree_le_mul _]
    push_cast [η]
    exact le_of_eq (by field [P.exponentBound_pos.ne'])
  have greatest {t : ℝ} (nonneg : w.abs q < 1 → 0 ≤ t) : P.M * t ≤ M' * t := by
    by_cases above : w.abs q < 1
    · exact mul_le_mul_of_nonneg_right (mod_cast P.M_le_degree _) (nonneg above)
    · simp [M', chart.sheared_eq, above]
  have gap_nonneg : 0 ≤ 2 * P.degreeGap * P.degreeUnit * σ := by positivity
  have rows (l) : M' * η - min (P.leastDegree * o l) (M' * o l) ≤ error - P.M * o l := by
    have least : P.M * o l ≤ P.leastDegree * o l + 2 * P.degreeGap * P.degreeUnit * σ := by
      push_cast [← P.leastDegree_add_eq, add_mul]
      gcongr
      exact le_of_abs_le (abs_coordinateOrder_le l)
    have upper : P.M * o l ≤ M' * o l :=
      greatest (coordinateOrder_nonneg <| (coprime l).abs_le_one ·)
    have min_ge : P.M * o l - 2 * P.degreeGap * P.degreeUnit * σ ≤
        min (P.leastDegree * o l) (M' * o l) := le_min (by linarith) (by linarith)
    linarith [rounding]
  have order_le : (-log (Place.abs w (MonomialChart.scale χ u))) ≤ pole + η := chart.order_mem.2
  have order_le_gap : (-log (Place.abs w (MonomialChart.scale χ u))) ≤ P.degreeGap * σ :=
    calc (-log (Place.abs w (MonomialChart.scale χ u))) ≤ pole + 2 * (σ / P.exponentBound) := order_le
      _ ≤ σ + 2 * σ := by grw [pole_le, div_le_self size_nonneg (mod_cast P.exponentBound_pos)]
      _ ≤ P.degreeGap * σ := by
          grw [← show 3 ≤ P.degreeGap by lia]
          exact le_of_eq (by ring)
  have pole_row : P.M * -pole ≤ M' * -pole :=
    greatest fun above ↦ by simp [pole, polarPlaces, above.ne]
  have scale_row : P.degreeUnit * (-log (Place.abs w (MonomialChart.scale χ u))) + M' * (-log (Place.abs w (MonomialChart.scale χ u))) ≤ error + P.M * pole :=
    calc _ ≤ P.degreeUnit * (P.degreeGap * σ) + M' * (pole + η) := by gcongr
      _ ≤ error + P.M * pole := by linarith [pole_row, rounding]
  have order_nonneg : 0 ≤ (-log (Place.abs w (MonomialChart.scale χ u))) := pole_nonneg.trans chart.order_mem.1
  have total := calc (P.degreeUnit + P.poleOrder χ.sheared (χ.e ·)) * (-log (Place.abs w (MonomialChart.scale χ u)))
    _ ≤ P.degreeUnit * (-log (Place.abs w (MonomialChart.scale χ u))) + M' * (-log (Place.abs w (MonomialChart.scale χ u))) +
          ∑ l, (M' * η - min (P.leastDegree * o l) (M' * o l)) := by
        grw [add_mul, WittJet.poleOrder_mul_le_add_sum (P.leastDegree_le_degree _) order_nonneg
          chart.rest_mem, add_assoc]
    _ ≤ error + P.M * pole + ∑ l, (error - P.M * o l) := by grw [scale_row, rows]
    _ = (card κ + 1) * error - P.M * (∑ l, o l - pole) := by
        simp [← Finset.mul_sum]
        ring
  rw [map_zpow₀, log_zpow, localLogCovolume, Int.cast_add, Int.cast_natCast]
  linarith [total]
end LogTangent
end
end

-- New.Vojta.TangentVectors.Extrapolation
section
open MvPolynomial WittJet WittVanishing Fintype Size Matrix Valuation
noncomputable section
namespace LogTangent
variable {A ν ι σ : Type} [CommRing A] [Fintype ν] [Fintype ι] [DecidableEq ν]
  [DecidableEq ι] {f : ν → MvPolynomial ι A} {P : ShortTangentParameters (ν ⊕ ι)}
  {j : ℕ} {s : FrameLengths P j}
variable (f s) in
structure JetPoint extends
    (tangentAtlas f s).VanishingChain (P.jetOrder + 1) (P.targetOrder j + 1) P.jetDegreeBound where
  Q : JetRing (AlgebraicClosure (ZMod p)) (ν ⊕ ι) (P.jetOrder + 1)
  totalDegree_le : ∀ sheared l, (map σ (centre f sheared l)).totalDegree ≤ P.H
  isAuxiliary : ∀ sheared, IsAuxiliary p (P.degree sheared) (P.poleOrder sheared)
    (pullback _ (graphShear fun l ↦ map σ (centre f sheared l)) Q)
  exponentBound_lt : P.exponentBound < p
namespace JetPoint
variable (Z : JetPoint f s) (g : BoundedValuation (P.jetOrder + 1) Z.x)
  (χ : MonomialChart (ν ⊕ ι) P.exponentBound) {t : ℕ}
abbrev point (l : ν ⊕ ι) : WittVector Z.p Z.S := Z.x (.inl (.point l))
abbrev frame : Matrix (ν ⊕ ι) (ν ⊕ ι) (WittVector Z.p Z.S) := of fun l k ↦ Z.x (.inl (.frame l k))
abbrev expansion : JetRing Z.S (ν ⊕ ι) (P.jetOrder + 1) := frameExpansion Z.point Z.frame Z.Q
def scaleUnit : (WittVector Z.p Z.S)ˣ := .mkOfMulEqOne (Z.x (.inl .scale)) (Z.x (.inr .scale))
  (by simpa [tangentAtlas] using Z.isPoint .scale)
@[simp] theorem value_scalePow (n : ℤ) :
    Z.value (χ.scalePow _ n) = (χ.scale Z.scaleUnit ^ n).val :=
  eval₂_unitVarPow _ n _ Z.scaleUnit rfl rfl
@[simp] theorem value_ofBase (q) : Z.value (ofBase q) = valueAt (Z.point ∘ .inr) (map Z.σ q) :=
  (eval₂_rename ..).trans (eval₂_map ..).symm
theorem value_coord_eq_coordDeriv (o : Option _) (k) :
    Z.value ((s.tangentChartFamily f).coord χ (o.elim (.scaleLogDeriv k) (.frame · k))) =
    coordDeriv (χ.e ·) (fun l ↦ map Z.σ (centre f χ.sheared l)) (χ.scale Z.scaleUnit)
      Z.point (Z.frame · k) (Z.value (χ.scaleLogDeriv _ k)) o := by
  have cast (e : ℤ) : Z.value e = e := map_intCast (eval₂Hom _ _) e
  cases o <;> simp [cast, coordDeriv, chartCoord, MonomialChart.coord, pderiv_map, mul_left_comm]
theorem abs_log_scale_le : |Real.log (g.v ((χ.scale Z.scaleUnit).val.coeff 0))| ≤ g.bound := by
  rw [MonomialChart.scale]
  cases χ.scaled
  · simp
  · have large : Real.exp (-g.bound) ≤ g.v (Z.scaleUnit.val.coeff 0) :=
      (g.le (.inr .scale)).exp_neg_le_of_mul_eq_one Z.scaleUnit.mul_inv
    exact abs_le.2 ⟨by simpa using Real.log_le_log (Real.exp_pos _) large,
      (g.le (.inl .scale)).log_le g.bound.coe_nonneg⟩
abbrev VanishesToOrder (t : ℕ) : Prop :=
  g.v.HasOrderAt Z.point (t * Z.p ^ P.jetOrder)
    ((P.atlasSize - P.jetDegreeBound) * g.bound * Z.p ^ P.jetOrder) Z.Q
theorem degree_le : ∀ α ∈ Z.Q.support, ∀ l, multidegree Z.p α l ≤ P.M * Z.p ^ P.jetOrder := by
  simpa [centre, graphShear, pullback, eval_genericWittPoint, MvPolynomial.map_id] using
    (Z.isAuxiliary false).degree_le
theorem Q_mem : Z.Q ∈ totalWeightLE Z.p (AlgebraicClosure (ZMod Z.p)) _ (P.atlasSize * Z.p ^ P.jetOrder) := by
  have degree_le : card (ν ⊕ ι) * P.M ≤ P.atlasSize := by
    (focus have := (P.card_le_growthScale_zero); have := (P.degree_le_growthScale_zero false); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact weightLE_mono (by grw [← degree_le, mul_assoc])
    (mem_totalWeightLE_of_multidegree_le Z.degree_le)
variable {Z g} in
theorem VanishesToOrder.mem_ball (order_ge : Z.VanishesToOrder g t) {R : ℕ}
    (hR : t * R ≤ P.jetDegreeBound) :
    Z.Q ∈ (g.v.wittDiscNorm Z.point (-(R * g.bound))).ball (AlgebraicClosure (ZMod Z.p))
      ((P.atlasSize * g.bound - t * (R * g.bound)) * Z.p ^ P.jetOrder) := by
  let θ := t * Z.p ^ P.jetOrder
  let c : ℝ := P.atlasSize * g.bound * Z.p ^ P.jetOrder
  have unit_disc : Z.Q ∈ (g.v.wittDiscNorm Z.point 0).ball (AlgebraicClosure (ZMod Z.p)) c :=
    ball_mono (le_of_eq (by push_cast; ring)) <| mem_ball_wittDiscNorm_of_mem_totalWeightLE
      g.bound.coe_nonneg (fun _ ↦ g.le _) g.bound.coe_nonneg Z.Q_mem
  have low_terms : g.v.HasOrderAt Z.point θ (c - θ * (R * g.bound)) Z.Q := by
    refine order_ge.mono ?_
    grw [← hR]
    exact le_of_eq (by push_cast [θ]; ring)
  exact ball_mono (le_of_eq (by push_cast [θ]; ring)) (low_terms.mem_ball (by positivity) unit_disc)
variable {Z g} in
theorem VanishesToOrder.expansion_mem_ball (order_ge : Z.VanishesToOrder g t)
    (ht : t + 1 ≤ P.targetOrder j) {β a L σ : ℝ} (ha : 0 < a)
    (le : ∀ i, g.v.WittSizeLE (AlgebraicClosure (ZMod Z.p)) (P.jetOrder + 1)
      (β * (s.tangentChartFamily f).coordWeight i + a)
      (Z.value ((s.tangentChartFamily f).coord χ i)))
    (hL : L = Real.log (g.v ((χ.scale Z.scaleUnit).val.coeff 0)))
    (hσ : σ = P.degreeUnit * (a - L / 2)) :
    Z.expansion ∈ (g.v.polydiscNorm Z.p _ fun k ↦ -(σ + (a + β * s.length k))).ball (AlgebraicClosure (ZMod Z.p))
      ((P.atlasSize * a - (t - 1) * σ - P.poleOrder χ.sheared (χ.e ·) * L) *
        Z.p ^ P.jetOrder) := by
  let U := χ.scale Z.scaleUnit
  let d := P.poleOrder χ.sheared (χ.e ·)
  let q : ℝ := Z.p ^ P.jetOrder
  have point : ∀ o, g.v.WittSizeLE (AlgebraicClosure (ZMod Z.p)) (P.jetOrder + 1) a
      (chartCoord (χ.e ·) (fun l ↦ map Z.σ (centre f χ.sheared l)) U Z.point o)
    | none => by simpa using! le .scale
    | some l => by simpa [MonomialChart.coord, chartCoord] using le (.point l)
  have deriv_le (o : Option _) (k) :
      g.v.WittSizeLE (AlgebraicClosure (ZMod Z.p)) (P.jetOrder + 1) (a + β * s.length k)
        (Z.value ((s.tangentChartFamily f).coord χ (o.elim (.scaleLogDeriv k) (.frame · k)))) :=
    (le _).mono (by cases o <;> exact (add_comm ..).le)
  simp only [Z.value_coord_eq_coordDeriv] at deriv_le
  have pos : 0 < a - L / 2 := by linarith [hL.trans_le ((point none).log_le ha.le)]
  have lt_σ : (2 * P.H + 3) * ((P.exponentBound + 1 + P.jetOrder) * (2 * a - L)) < σ := by
    rw [hσ]
    refine (mul_lt_mul_of_pos_right (Nat.cast_lt.2 P.mul_lt_degreeUnit) pos).trans_eq' ?_
    push_cast
    ring
  let h : ℝ := g.bound
  let D := P.atlasSize
  have L_le : |L| ≤ h := hL ▸ Z.abs_log_scale_le g χ
  have d_le : d.natAbs ≤ P.growthScale 3 := P.natAbs_poleOrder_le _ χ.natAbs_e_le
  have t_le : t + 1 ≤ P.growthScale 2 := ht.trans (P.targetOrder_le_growthScale_two _)
  have d_le_D : d.natAbs ≤ D := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have tC_le_D : t * P.degreeUnit ≤ D := by (focus have := (P.degreeUnit_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have pole_le : d * L ≤ D * h := by
    grw [le_abs_self (d * L), abs_mul, L_le, ← d_le_D]
    simp
  have mul_le : t * σ ≤ D * (a + h) :=
    calc t * σ = (t * P.degreeUnit : ℕ) * (a - L / 2) := by rw [hσ, Nat.cast_mul, mul_assoc]
      _ ≤ D * (a + h) := by
          gcongr ?_ * ?_
          · exact_mod_cast tC_le_D
          · linarith [neg_le_abs L, abs_nonneg L]
  let ρ := (3 * D : ℕ) * h
  let μ := D * a * q
  have tiny : Z.Q ∈ (g.v.wittDiscNorm Z.point (-ρ)).ball (AlgebraicClosure (ZMod Z.p))
      (μ - (t - 1) * q * (σ + ρ) - d * L * q) := by
    have t16 : t ≤ P.growthScale 16 :=
      ((Nat.le_succ t).trans t_le).trans (P.growthScale.mono (show 2 ≤ 16 by decide))
    have small3 : 3 ≤ P.growthScale 10 :=
      (show 3 ≤ 2 + 2 by decide).trans (GrowthScale.add_le (P.growthScale.two_le 9) (P.growthScale.two_le 9))
    have d16 : 3 * D ≤ P.growthScale 16 :=
      (GrowthScale.mul_le small3 (le_refl D)).trans (P.growthScale.mono (show 11 ≤ 16 by decide))
    have allowed : t * (3 * D) ≤ P.jetDegreeBound := P.le_jetDegreeBound (GrowthScale.mul_le t16 d16)
    have order_t : Z.Q ∈ (g.v.wittDiscNorm Z.point (-ρ)).ball (AlgebraicClosure (ZMod Z.p)) ((D * h - t * ρ) * q) :=
      order_ge.mem_ball allowed
    refine ball_mono ?_ order_t
    have σ_nonneg : 0 ≤ σ := hσ ▸ by positivity
    calc (D * h - t * ρ) * q
      _ ≤ (D * a - (t - 1) * (σ + ρ) - d * L) * q := by
          gcongr ?_ * q
          push_cast [ρ]
          linarith [pole_le, mul_le, σ_nonneg]
      _ = μ - (t - 1) * q * (σ + ρ) - d * L * q := by ring
  let Q' := pullback _ (graphShear fun l ↦ map Z.σ (centre f χ.sheared l)) Z.Q
  have pole : HasPoleOrderLE Z.p d (χ.e ·) Q' :=
    (Z.isAuxiliary _).pole _ fun l ↦ (χ.natAbs_e_le l).trans_lt Z.exponentBound_lt
  let n := card (ν ⊕ ι) * P.degree χ.sheared
  have degree : Q' ∈ totalWeightLE Z.p (AlgebraicClosure (ZMod Z.p)) _ (n * Z.p ^ P.jetOrder) := by
    simpa only [n, mul_assoc] using mem_totalWeightLE_of_multidegree_le (Z.isAuxiliary _).degree_le
  have le_D : d.natAbs + (P.exponentBound + 1) * n ≤ D := by
    (focus have := (P.exponentBound_le_growthScale_zero); have := (P.card_le_growthScale_zero); have := (P.degree_le_growthScale_zero χ.sheared); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have schwarz : Z.expansion ∈ (g.v.polydiscNorm Z.p _ fun k ↦ -(σ + (a + β * s.length k))).ball
      (AlgebraicClosure (ZMod Z.p)) (μ - (t - 1) * q * σ - d * L * q) := by
    subst hL
    exact schwarz_lemma_chart (by simp) P.H_pos (Z.totalDegree_le _) χ.natAbs_e_le
      deriv_le ha.le (coord := point) (hσ := lt_σ) (pole := pole) (degree := degree)
      (hρ := by positivity) (hb := le_D) (hμ := show μ = D * a * q from rfl) (hQ := tiny)
  have bound_eq : μ - (t - 1) * q * σ - d * L * q = (D * a - (t - 1) * σ - d * L) * q := by ring
  exact bound_eq ▸ schwarz
variable {Z g} in
theorem VanishesToOrder.clearsPoles (order_ge : Z.VanishesToOrder g t)
    (ht : t + 1 ≤ P.targetOrder j) {I}
    (low : monomialWeight Z.p I ≤ ((t + 1 : ℕ) * Z.p ^ P.jetOrder : ℝ))
    (light : I.weight (coordWeight Z.p _ (s.excess · : _ → ℝ)) ≤
      (P.M * Z.p ^ P.jetOrder) • ∑ k, (s.excess k : ℝ)) :
    (s.tangentChartFamily f).ClearsPoles (P.jetOrder + 1) P.jetDegreeBound Z.σ Z.x g.v
      (Z.expansion.coeff I) := by
  refine .of_pos fun χ β hβ a ha le ↦ ?_
  let U := χ.scale Z.scaleUnit
  let L := Real.log (g.v (U.val.coeff 0))
  let C := P.degreeUnit
  let d := P.poleOrder χ.sheared (χ.e ·)
  let σ := C * (a - L / 2)
  let q : ℝ := Z.p ^ P.jetOrder
  let γ := s.coeffBound
  simp only [Z.value_scalePow]
  show WittVector.ghostComponent P.jetOrder (U ^ (C + d : ℤ)).val * Z.expansion.coeff I ∈
    g.v.ball (AlgebraicClosure (ZMod Z.p)) ((β * γ + P.jetDegreeBound * a) * q)
  let B := (P.atlasSize * a - (t - 1) * σ - d * L) * q
  have schwarz : Z.expansion ∈
      (g.v.polydiscNorm Z.p _ fun k ↦ -(σ + a + β * s.length k)).ball (AlgebraicClosure (ZMod Z.p)) B := by
    simpa only [add_assoc] using order_ge.expansion_mem_ball χ ht ha le rfl rfl
  have length_le : I.weight (coordWeight Z.p _ s.length) ≤ γ * q := by
    grw [weight_coordWeight_add, weight_coordWeight_const, nsmul_eq_mul, light, low, ht]
    exact le_of_eq (by push_cast [γ, FrameLengths.coeffBound, nsmul_eq_mul]; ring)
  have σ_nonneg : 0 ≤ σ := by
    have L_le : L ≤ a := WittSizeLE.log_le (by simpa using! le .scale) ha.le
    positivity [show 0 ≤ a - L / 2 by linarith]
  have cauchy : Z.expansion.coeff I ∈
      g.v.ball (AlgebraicClosure (ZMod Z.p)) (B + ((t + 1 : ℕ) * q * (σ + a) + β * (γ * q))) :=
    coeff_mem_ball_of_weight_le schwarz (by positivity) hβ low length_le
  have degree_le : P.atlasSize + 2 * C + (t + 1) ≤ P.jetDegreeBound :=
    P.le_jetDegreeBound (by (focus have := (ht.trans (P.targetOrder_le_growthScale_two _)); have := (show C ≤ _ from P.degreeUnit_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  refine ghostComponent_zpow_mul_mem_ball_iff.2 (ball_mono (le_sub_iff_add_le'.2 ?_) cauchy)
  calc (C + d : ℤ) * L * q + (B + ((t + 1 : ℕ) * q * (σ + a) + β * (γ * q)))
    _ = (β * γ + (P.atlasSize + 2 * C + (t + 1) : ℕ) * a) * q := by
        push_cast
        ring
    _ ≤ (β * γ + P.jetDegreeBound * a) * q := by grw [degree_le]
theorem coeff_expansion_mem (I) :
    Z.expansion.coeff I ∈ valuesDegreeLE (P.jetOrder + 1) P.jetDegreeBound Z.x := by
  have isobaric := isIsobaricBelow_valuesWeightLE (P.jetOrder + 1) Z.x
  refine valuesDegreeLE_mono (P.le_jetDegreeBound (c := P.atlasSize) (P.growthScale.mono (show 10 ≤ 17 by decide))) ?_
  simpa using! coeff_frameExpansion_mem valuesWeightLE_mono zero_le_one Z.Q_mem
    (fun _ ↦ isobaric _) (fun _ _ ↦ isobaric _) I
theorem vanishesToOrder (ht : t ≤ P.targetOrder j) : ∀ g ∈ Z.T t, Z.VanishesToOrder g t := by
  induction t with
  | zero =>
    intro g _ I low
    exact ((Nat.not_lt_zero _) ((Set.mem_Iio.mp low).trans_eq (Nat.zero_mul _))).elim
  | succ t ih =>
  intro g hg
  have small : HasSmallLightTerms g.v Z.point Z.frame (s.excess · : _ → ℝ) (P.M * Z.p ^ P.jetOrder)
      ((t + 1) * Z.p ^ P.jetOrder) (-(P.jetDegreeBound * g.bound) * Z.p ^ P.jetOrder) Z.Q := by
    refine hasSmallLightTerms_iff.2 fun J low light ↦ ?_
    have clears (g') (hg' : g' ∈ Z.T t) : (s.tangentChartFamily f).ClearsPoles (P.jetOrder + 1)
        P.jetDegreeBound Z.σ Z.x g'.v (Z.expansion.coeff J) :=
      (ih (by omega) g' hg').clearsPoles ht (mod_cast low.le) light
    exact (Z.cleared () t _ (Z.coeff_expansion_mem J) clears).1 g hg
  have inverse : Z.frame.det * Z.x (.inr .frame) = 1 := by
    simpa only [tangentAtlas, eval₂_det_X] using! Z.isPoint .frame
  have det_large : Real.exp (-g.bound) ≤ g.v (Z.frame.det.coeff 0) :=
    (g.le _).exp_neg_le_of_mul_eq_one inverse
  refine (hasOrderAt_of_light g.bound.coe_nonneg Z.degree_le (fun _ _ ↦ g.le _) (by simp) small
    det_large).mono ?_
  set N := card (ν ⊕ ι)
  let loss := (N + 1) * (N * P.M) * ((P.jetOrder + 1) * (2 * N + 1))
  have loss_le : loss ≤ P.atlasSize := by
    unfold loss
    (focus have := (P.card_le_growthScale_zero); have := (P.degree_le_growthScale_zero false); have := (P.jetOrder_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  calc _ = (loss - P.jetDegreeBound : ℝ) * g.bound * Z.p ^ P.jetOrder := by
        push_cast [loss]
        ring
    _ ≤ _ := by gcongr
end JetPoint
theorem hasIntegralPolynomial_tangentAtlas [Fintype σ] [Nonempty σ] {s : FrameLengths P (card σ)}
    (e : σ ↪ ι) (hf : ∀ i, (f i).totalDegree ≤ P.H)
    (𝒯 : (tangentAtlas f s).VanishingChain (P.jetOrder + 1) (P.targetOrder (card σ) + 1)
      P.jetDegreeBound)
    (hp : P.jetDegreeBound < 𝒯.p) :
    𝒯.HasIntegralPolynomial (.point ∘ .inr ∘ e) (P.relationDegree (card σ)) := by
  classical
  have exponent_le : P.exponentBound ≤ P.jetDegreeBound :=
    P.le_jetDegreeBound (by (focus have := (P.exponentBound_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have centre_le (sheared l) : (map 𝒯.σ (centre f sheared l)).totalDegree ≤ P.H :=
    (totalDegree_map_le _ _).trans (by cases sheared <;> cases l <;> simp [centre, hf])
  obtain ⟨Q, Q_ne, hQ⟩ := P.exists_isAuxiliary (c := fun s l ↦ map 𝒯.σ (centre f s l))
    (origin := by simp [centre, Pi.zero_def]) (centre_le true)
  let Z : JetPoint f s := ⟨𝒯, Q, centre_le, hQ, exponent_le.trans_lt hp⟩
  let i : σ ↪ ν ⊕ ι := e.trans .inr
  obtain ⟨y, value_ne⟩ := exists_eval_ne_zero (p := Z.p) Q_ne
  let κ := eliminationDegree (card σ * (P.jetOrder + 1)) (card (ν ⊕ ι) * P.M + 1)
  have add_le : P.atlasSize + κ + 1 ≤ P.jetDegreeBound :=
    P.add_eliminationDegree_lt (card_le_of_embedding i)
  have κ_lt : κ < P.jetDegreeBound := by omega
  obtain ⟨h : MvPolynomial σ (AlgebraicClosure (ZMod Z.p)), ne_zero, totalDegree_le : h.totalDegree ≤ κ, eliminates⟩ :=
    exists_aeval_mem_ball_of_eval_ne_zero (S := Z.S) value_ne i Z.degree_le (hκ := rfl)
      (κ_lt.trans hp)
  let T := (Finset.univ.map i)ᶜ
  have order_eq : P.targetOrder (card σ) = T.card * P.M + 1 := by
    simp [T, Finset.card_compl, ShortTangentParameters.targetOrder]
  let t (l) := (Z.point (i l)).coeff 0
  have value (g) (hg : g ∈ Z.T (P.targetOrder (card σ))) :
      aeval t h ∈ g.v.ball (AlgebraicClosure (ZMod Z.p)) (-g.bound) := by
    have order_ge : g.v.HasOrderAt Z.point ((T.card * P.M + 1) * Z.p ^ P.jetOrder)
        (-((κ + 1) * g.bound) * Z.p ^ P.jetOrder) Q := by
      refine order_eq ▸ (Z.vanishesToOrder le_rfl g hg).mono ?_
      grw [← add_le]
      exact le_of_eq (by push_cast; ring)
    exact eliminates g.v T g.bound.coe_nonneg (fun _ ↦ g.le _) (by simp [T]) order_ge
  obtain ⟨l⟩ := ‹Nonempty σ›
  have t_mem (g : BoundedValuation (P.jetOrder + 1) Z.x) : t l ∈ g.v.ball (AlgebraicClosure (ZMod Z.p)) g.bound :=
    (g.le _).coeff_zero_mem P.jetOrder.succ_pos
  show ∃ R : MvPolynomial σ (AlgebraicClosure (ZMod Z.p)), R ≠ 0 ∧ R.coeff 0 = 0 ∧
    R.totalDegree ≤ P.jetDegreeBound ^ (card σ - 1) ∧
    ∀ g ∈ Z.T (P.targetOrder (card σ)), aeval t R ∈ g.v.ball (AlgebraicClosure (ZMod Z.p)) 0
  obtain _ | _ := subsingleton_or_nontrivial σ
  ·
    have := uniqueOfSubsingleton l
    refine ⟨X l, X_ne_zero l, by simp, by simp, fun g hg ↦ ?_⟩
    have constant : t = fun _ ↦ t l := funext fun _ ↦ congrArg t (Subsingleton.elim ..)
    have integral : g.v (t l) ≤ 1 :=
      le_one_of_aeval_mem_ball ne_zero (t_mem g) (constant ▸ value g hg)
    simpa [mem_ball] using integral
  ·
    have degree_le := calc (h * X l).totalDegree
      _ ≤ κ + 1 := by grw [totalDegree_mul, totalDegree_X, totalDegree_le]
      _ ≤ P.jetDegreeBound := κ_lt
      _ ≤ P.jetDegreeBound ^ (card σ - 1) := Nat.le_self_pow (Nat.sub_ne_zero_of_lt one_lt_card) _
    exact ⟨h * X l, by simpa, by simp [← constantCoeff_eq], degree_le,
      fun g hg ↦ by simpa using mul_mem_ball (value g hg) (t_mem g)⟩
end LogTangent
end
end

-- New.Vojta.TangentVectors.Minima
section
open MvPolynomial NumberField WittVanishing Real Fintype Matrix Module Size
noncomputable section
namespace LogTangent
variable {F ι σ : Type} [Field F] [NumberField F] [Fintype ι]
  {P : ShortTangentParameters (ι ⊕ ι)}
  {f : ι → MvPolynomial ι (𝓞 F)} {x : ι → F}
  {Λ W ℓ : ℝ} {q : ℕ+} {j : ℕ}
theorem exists_frameLengths {P : ShortTangentParameters ι} (ℓ_pos : 0 < ℓ) {t : ι → ℝ} {D : ℝ}
    {S : Finset ι} (card_S : S.card = j) (shortest : ∀ a ∈ S, ∀ a' ∉ S, t a ≤ t a')
    (long : ℓ ≤ ∑ a ∈ S, t a) (le_sum : ∀ a ∈ S, t a ≤ ∑ a ∈ S, t a + D) :
    ∃ s : FrameLengths P j, (∀ a, t a ≤ s.length a) ∧
      s.coeffBound + P.M * ℓ ≤ P.M * ∑ a, t a + (ℓ + D) := by
  classical
  set T := ∑ a ∈ S, t a
  have T_pos : 0 < T := ℓ_pos.trans_le long
  obtain ⟨b, b_mem, pos⟩ : ∃ b ∈ S, 0 < t b := Finset.exists_lt_of_sum_lt (by simpa using T_pos)
  obtain ⟨last, mem, le_c⟩ : ∃ last ∈ S, ∀ a ∈ S, t a ≤ t last := S.exists_max_image t ⟨b, b_mem⟩
  set c := t last
  have c_le : ∀ a ∉ S, c ≤ t a := shortest last mem
  have c_nonneg : 0 ≤ c := pos.le.trans (le_c b b_mem)
  refine ⟨{ cutoff := .mk c c_nonneg, excess a := (t a - c).toNNReal },
    fun a ↦ sub_le_iff_le_add'.1 (le_coe_toNNReal _), ?_⟩
  have excess_eq : ∑ a, max (t a - c) 0 = ∑ a ∈ Sᶜ, (t a - c) := by
    rw [← Fintype.sum_ite_mem Sᶜ]
    exact Finset.sum_congr rfl fun a _ ↦ by grind [Finset.mem_compl]
  have gap := calc P.M * ℓ - (ℓ + D)
    _ = (P.M - 1) * ℓ - D := by ring
    _ ≤ (P.M - 1) * T - D := by
        gcongr
        exact sub_nonneg.2 (mod_cast P.M_pos)
    _ ≤ P.M * T - c := by linarith [le_sum last mem]
  rw [FrameLengths.coeffBound, ShortTangentParameters.targetOrder, ← card_S, ← S.card_compl]
  push_cast [coe_toNNReal', excess_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linear_combination gap + P.M * S.sum_add_sum_compl t
variable [DecidableEq ι]
variable (P f x Λ W ℓ j) in
structure LargeMinimaBasis extends IsZeroOfBoundedHeight P f x Λ W ℓ, FrameLengths P j where
  q : ℕ+
  coprime : ∀ l, IsPrimeTo (x l) q
  eq_pow : ∃ b, q = b ^ (ShortTangentParameters.exponentBound P)
  log_mem : log q ∈ Set.Icc (2 * W) (4 * W)
  frame : Matrix (Unit ⊕ ι ⊕ ι) (ι ⊕ ι) F
  det_ne_zero : frame.toRows₂.det ≠ 0
  isShort (k) : (tangentBox (ShortTangentParameters.exponentBound P) q f x).IsShort (toFrameLengths.length k) (frame.col k)
  coeffBound_le : toFrameLengths.coeffBound + P.M * ℓ ≤
    P.M * placeAverage (localLogCovolume (ShortTangentParameters.exponentBound P) q (Sum.elim (0 : ι → F) x)) + 2 * W
namespace LargeMinimaBasis
variable (Z : LargeMinimaBasis P f x Λ W ℓ j) {u : Fˣ} {w : Place F}
  {χ : MonomialChart (ι ⊕ ι) P.exponentBound}
theorem placeAverage_le : placeAverage (localSize Z.q (Sum.elim (0 : ι → F) x)) ≤ 9 * W := by
  have mean_le : placeAverage (localSize Z.q (Sum.elim (0 : ι → F) x)) ≤ 2 * (log Z.q + ∑ l, absLogHeight₁ (x l)) :=
    (isEffectiveOfDegreeLE_torusLocalHeight _).placeAverage_le.trans_eq
      (by simp [absLogHeight₁_natCast])
  linarith [Z.log_mem.2, Z.height_le, Z.heightBound_pos]
theorem coeffBound_le_mul_add : Z.coeffBound ≤ P.M * ((card (ι ⊕ ι)) * (9 * W)) + 2 * W := by
  have local_le (w) : localLogCovolume (ShortTangentParameters.exponentBound P) Z.q (Sum.elim (0 : ι → F) x) w ≤ (card (ι ⊕ ι)) * localSize Z.q (Sum.elim (0 : ι → F) x) w := by
    calc _ ≤ ∑ l, coordinateOrder Z.q (Sum.elim (0 : ι → F) x) w l := sub_le_self _ poleSize_mem_Icc.1
      _ ≤ (card (ι ⊕ ι)) • localSize Z.q (Sum.elim (0 : ι → F) x) w :=
          Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ le_of_abs_le (abs_coordinateOrder_le l)
      _ = _ := nsmul_eq_mul ..
  calc _ ≤ P.M * placeAverage (localLogCovolume (ShortTangentParameters.exponentBound P) Z.q (Sum.elim (0 : ι → F) x)) + 2 * W :=
        Z.coeffBound_le.trans' (le_add_of_nonneg_right (by positivity [Z.length_pos]))
    _ ≤ _ := by
      have hs : (localSize Z.q (Sum.elim (0 : ι → F) x)).HasFiniteSupport :=
        hasFiniteSupport_torusLocalHeight _
      grw [placeAverage_mono local_le hasFiniteSupport_localLogCovolume
        (hs.mul_right (fun _ ↦ (card (ι ⊕ ι) : ℝ))), placeAverage_const_mul, Z.placeAverage_le]
def point (u : Fˣ) : AtlasVariable (ι ⊕ ι) ⊕ InverseVariable → F
  | .inl (.point l) => (Sum.elim (0 : ι → F) x) l
  | .inl .scale => u
  | .inl (.frame l k) => Z.frame (.inr l) k
  | .inl (.scaleLogDeriv k) => Z.frame (.inl ()) k
  | .inr .scale => u⁻¹.val
  | .inr .frame => Z.frame.toRows₂.det⁻¹
theorem coeffBound_nonneg : 0 ≤ Z.coeffBound := by
  unfold FrameLengths.coeffBound
  positivity
theorem abs_coordWeight_le (i) : |(Z.tangentChartFamily f).coordWeight i| ≤ Z.coeffBound := by
  match i with
  | .point _ | .scale => exact abs_zero.trans_le Z.coeffBound_nonneg
  | .frame _ k | .scaleLogDeriv k =>
    have one_le_M : 1 ≤ P.M := P.M_pos
    have one_le_order : 1 ≤ P.targetOrder j := Nat.succ_pos _
    calc |Z.length k| = Z.excess k + Z.cutoff := by rw [abs_of_nonneg (by positivity), add_comm]
      _ ≤ ∑ k, Z.excess k + Z.cutoff := by
          grw [← Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ k)]
      _ ≤ P.M * ∑ k, Z.excess k + P.targetOrder j * Z.cutoff := by
          grw [← one_le_M, ← one_le_order]
          simp
theorem absLogHeight₁_point_le (height_u : absLogHeight₁ u.val ≤ 60 * W) (i) :
    absLogHeight₁ (Z.point u (.inl i)) ≤ (Z.tangentChartFamily f).coordWeight i + 60 * W := by
  have W_pos := Z.heightBound_pos
  have height_le : 4 * ∑ l, absLogHeight₁ (x l) ≤ W := Z.height_le
  match i with
  | .point l =>
    have le_sum : absLogHeight₁ ((Sum.elim (0 : ι → F) x) l) ≤ ∑ l, absLogHeight₁ (x l) := by
      simpa using Finset.single_le_sum (fun l _ ↦ absLogHeight₁_nonneg ((Sum.elim (0 : ι → F) x) l)) (Finset.mem_univ l)
    exact le_sum.trans (by linarith)
  | .scale => exact height_u.trans_eq (zero_add _).symm
  | .frame _ k | .scaleLogDeriv k =>
    exact (absLogHeight₁_le_of_isShort (Z.isShort k) Z.coprime (by positivity) _).trans
      (by linarith)
theorem aeval_ofBase (g : MvPolynomial ι (𝓞 F)) : aeval (Z.point u) (ofBase g) = aeval x g :=
  aeval_rename ..
theorem aeval_scalePow (n : ℤ) : aeval (Z.point u) (χ.scalePow (𝓞 F) n) = (χ.scale u).val ^ n :=
  (eval₂_unitVarPow _ n _ u rfl rfl).trans (Units.val_zpow_eq_zpow_val ..)
theorem aeval_coord (l : ι ⊕ ι) :
    aeval (Z.point u) (χ.coord f l) = (χ.scale u).val ^ (-χ.e l : ℤ) * (Sum.elim (0 : ι → F) x) l := by
  have centre_eq (s) : aeval x (centre f s l) = 0 := by
    cases s <;> cases l <;> simp [centre, Z.root]
  simp [MonomialChart.coord, aeval_scalePow, aeval_ofBase, point, centre_eq]
theorem aeval_scaleLogDeriv (chart : IsChartAt Z.q (Sum.elim (0 : ι → F) x) w u χ) (k : ι ⊕ ι) :
    aeval (Z.point u) (χ.scaleLogDeriv (𝓞 F) k) =
      (polarPlaces (ShortTangentParameters.exponentBound P) Z.q (Sum.elim (0 : ι → F) x)).indicator (fun _ ↦ Z.frame (.inl ()) k) w := by
  cases eq : χ.moving <;> simp [MonomialChart.scaleLogDeriv, ← chart.moving_iff, eq, point]
theorem aeval_coord_frame (chart : IsChartAt Z.q (Sum.elim (0 : ι → F) x) w u χ) (l k : ι ⊕ ι) :
    aeval (Z.point u) ((Z.tangentChartFamily f).coord χ (.frame l k)) =
      (χ.scale u).val ^ (-χ.e l : ℤ) * (tangentBox (ShortTangentParameters.exponentBound P) Z.q f x).forms w (Z.frame.col k) (.inr l) := by
  let δ := Z.frame.col k
  let a := (polarPlaces (ShortTangentParameters.exponentBound P) Z.q (Sum.elim (0 : ι → F) x)).indicator (fun _ ↦ δ (.inl ())) w
  let dc := derivAlong x (δ ∘ .inr ∘ .inr) (centre f χ.sheared l)
  set U := (χ.scale u).val ^ (-χ.e l : ℤ)
  have exponent_eq : a * χ.e l = a * w.ord ((Sum.elim (0 : ι → F) x) l) := by
    by_cases polar : w ∈ polarPlaces (ShortTangentParameters.exponentBound P) Z.q (Sum.elim (0 : ι → F) x) <;> simp [a, polar, chart.exponent_eq]
  calc _ = U * (δ (.inr l) - dc) - χ.e l * (U * (Sum.elim (0 : ι → F) x) l * a) := by
        simp [aeval_scalePow, aeval_coord, aeval_ofBase, Z.aeval_scaleLogDeriv chart, point,
          derivAlong_apply, mul_comm (Z.frame _ _), U, a, dc, δ]
    _ = U * (δ (.inr l) - dc - (Sum.elim (0 : ι → F) x) l * (a * χ.e l)) := by ring
    _ = _ := by rw [exponent_eq, tangentBox_forms_inr, ← chart.sheared_eq]
theorem abs_coord_le (chart : IsChartAt Z.q (Sum.elim (0 : ι → F) x) w u χ) :
    ∀ i, w.abs (aeval (Z.point u) ((Z.tangentChartFamily f).coord χ i)) ≤
      exp (w.arch * (Z.tangentChartFamily f).coordWeight i)
  | .point l => by
    rw [aeval_coord]
    exact chart.abs_zpow_mul_le (by simpa using abs_le_exp_neg_coordinateOrder l)
  | .scale => by
    grw [aeval_scalePow, zpow_one, chart.abs_scale_le, ← poleSize_mem_Icc.1]
    simp
  | .frame l k => by
    rw [Z.aeval_coord_frame chart]
    exact chart.abs_zpow_mul_le (abs_forms_le (Z.isShort k) w l)
  | .scaleLogDeriv k => by
    grw [map_mul, aeval_scalePow, Z.aeval_scaleLogDeriv chart, zpow_one, map_mul,
      chart.abs_scale_le, Real.exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact abs_indicator_le (Z.isShort k) w
theorem coeffBound_add_le_placeAverage {χ : Place F → MonomialChart (ι ⊕ ι) (ShortTangentParameters.exponentBound P)}
    (chart : ∀ w, IsChartAt Z.q (Sum.elim (0 : ι → F) x) w u (χ w)) :
    Z.coeffBound + ℓ ≤ placeAverage fun w ↦ log <| w.abs <|
      aeval (Z.point u) ((Z.tangentChartFamily f).multiplier (χ w)) := by
  let E : ℝ := ((card (ι ⊕ ι)) + 1) * ((2 * P.degreeGap + 2) * P.degreeUnit)
  let multiplier c := aeval (Z.point u) ((Z.tangentChartFamily f).multiplier c)
  let μ w := log (Place.abs w (multiplier (χ w)))
  have finite : μ.HasFiniteSupport := hasFiniteSupport_log_abs_apply multiplier _
  have local_le w : P.M * localLogCovolume (ShortTangentParameters.exponentBound P) Z.q (Sum.elim (0 : ι → F) x) w ≤ μ w + E * localSize Z.q (Sum.elim (0 : ι → F) x) w := by
    simpa only [μ, multiplier, Z.aeval_scalePow] using (chart w).mul_localLogCovolume_le
      (Sum.rec (by simp [IsPrimeTo]) Z.coprime)
  have average_le :
      P.M * placeAverage (localLogCovolume (ShortTangentParameters.exponentBound P) Z.q (Sum.elim (0 : ι → F) x)) ≤ placeAverage μ + E * (9 * W) := by
    have hs : (localSize Z.q (Sum.elim (0 : ι → F) x)).HasFiniteSupport :=
      hasFiniteSupport_torusLocalHeight _
    have hv : (localLogCovolume P.exponentBound Z.q (Sum.elim (0 : ι → F) x)).HasFiniteSupport :=
      hasFiniteSupport_localLogCovolume
    have he : Function.HasFiniteSupport fun w ↦ E * localSize Z.q (Sum.elim (0 : ι → F) x) w :=
      hs.mul_right (fun _ ↦ E)
    grw [← placeAverage_const_mul, placeAverage_mono local_le
      (hv.mul_right (fun _ ↦ (P.M : ℝ))) (finite.add he), placeAverage_add finite he,
      placeAverage_const_mul, Z.placeAverage_le]
  have budget : (9 * E + 2) * W + ℓ ≤ P.M * ℓ := by
    have ℓ_pos := Z.length_pos
    grw [Z.le_mul_length, ← P.mul_degreeGap_lt_M.nat_succ_le]
    exact le_of_eq (by push_cast [E]; ring)
  linear_combination Z.coeffBound_le + average_le + budget
theorem coeffBound_add_le_atlasSize_mul : Z.coeffBound + 60 * W ≤ P.atlasSize * ℓ := by
  have ℓ_pos := Z.length_pos
  have factor_le : (9 * P.M * (card (ι ⊕ ι)) + 62) * P.precision ≤ P.atlasSize := by
    have le_scale : 62 ≤ P.growthScale 0 := by
      grind [P.jetOrder_le_growthScale_zero, P.mul_add_one_le_jetOrder]
    (focus have := (P.card_le_growthScale_zero); have := (P.degree_le_growthScale_zero false); have := (P.precision_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  calc _ ≤ (9 * P.M * (card (ι ⊕ ι)) + 62) * W := by linarith [Z.coeffBound_le_mul_add]
    _ ≤ ((9 * P.M * (card (ι ⊕ ι)) + 62) * P.precision : ℕ) * ℓ := by
        grw [Z.le_mul_length]
        simp [mul_assoc]
    _ ≤ _ := by grw [factor_le]
theorem hasLargeMultipliers : ∃ u, (tangentAtlas f Z.toFrameLengths).HasLargeMultipliers (.top F)
    (P.atlasSize * ℓ) ℓ (Z.point u) := by
  have W_pos := Z.heightBound_pos
  have r_le : ((ShortTangentParameters.exponentBound P) : ℝ) ≤ W := Z.natCast_le (by (focus have := (P.exponentBound_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  obtain ⟨u, height_u, charts⟩ :=
    exists_forall_isChartAt (Sum.elim (0 : ι → F) x) P.exponentBound_pos Z.eq_pow (by linarith [Z.log_mem.1])
  choose χ chart using charts
  have field_le : 10 * logDegreeRootDiscr F ≤ W :=
    mod_cast Z.mul_logDegreeRootDiscr_le (c := 10) (by (focus exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  replace height_u : absLogHeight₁ u.val ≤ 60 * W := by linarith [Z.placeAverage_le]
  have add_le : Z.coeffBound + 60 * W ≤ P.atlasSize * ℓ := Z.coeffBound_add_le_atlasSize_mul
  have bound_le : Z.coeffBound ≤ P.atlasSize * ℓ := by linarith
  refine ⟨u, {
    isPoint
      | .scale => by simp [tangentAtlas, point]
      | .frame => ?determinant
    height_le i := by
      grw [Z.absLogHeight₁_point_le height_u, le_of_abs_le (Z.abs_coordWeight_le i), add_le]
    abs_coordWeight_le _ i := (Z.abs_coordWeight_le i).trans bound_le
    abs_γ_le _ := (abs_of_nonneg Z.coeffBound_nonneg).trans_le bound_le
    exists_chart _ := ⟨χ, fun w i ↦ ?integral, fun w ↦ ?multiplier_ne_zero, ?surplus⟩ }⟩
  case determinant =>
    simp only [tangentAtlas, eval₂_det_X]
    exact mul_inv_cancel₀ Z.det_ne_zero
  case integral => exact OrderWithModulus.isNear_top (Z.abs_coord_le (chart w) i)
  case multiplier_ne_zero => simp [tangentAtlas, aeval_scalePow, zpow_ne_zero]
  case surplus => exact Z.coeffBound_add_le_placeAverage chart
theorem hasBoundedHeightRelation [Fintype σ] [Nonempty σ] [HasSmallInterpolants F]
    (Z : LargeMinimaBasis P f x Λ W ℓ (card σ)) (e : σ ↪ ι) {R κ : ℕ} (hR : 2 ≤ R)
    (hκ : P.width (card σ) ^ 18 ≤ κ) (hW : R ^ κ * (Λ + degreeDiscrError F κ) ≤ W) :
    HasBoundedHeightRelation (P.relationDegree (card σ)) (ℓ / R) (x ∘ e) := by
  set D := P.relationDegree (card σ)
  let a := ((D + 1) ^ (card σ + 2)) ^ 3
  let b := P.atlasSize + a
  set Y := R ^ b
  let γ := ℓ / (2 * a * R)
  have a_pos : 0 < a := by positivity
  have ℓ_pos := Z.length_pos
  have share_eq : 2 * (a * γ) = ℓ / R := by simp [γ, field]
  have surplus_le : a * γ ≤ ℓ := by
    linarith [share_eq, div_le_self ℓ_pos.le (show (1 : ℝ) ≤ R from mod_cast one_le_two.trans hR)]
  have height_le : P.atlasSize * ℓ ≤ Y * γ :=
    have scale (A B r : ℕ) (ha : 0 < A) (hr : 0 < r) :
        (B : ℝ) * ℓ = ((2 * B * (r * A) : ℕ) : ℝ) * (ℓ / (2 * A * r)) := by
      push_cast
      field_simp
      <;> ring
    calc _ = (2 * P.atlasSize * (R * a) : ℕ) * γ :=
          scale a P.atlasSize R a_pos (by omega)
      _ ≤ (2 ^ P.atlasSize * R ^ a : ℕ) * γ := by
          grw [Nat.mul_le_pow (by omega) P.atlasSize, Nat.mul_le_pow (by omega) a]
      _ ≤ Y * γ := by grw [hR, ← pow_add]
  let 𝒜 := tangentAtlas f Z.toFrameLengths
  obtain ⟨u, large⟩ : ∃ u, 𝒜.HasLargeMultipliers (.top F) (Y * γ) (a * γ) (Z.point u) :=
    Z.hasLargeMultipliers.imp fun _ large ↦ large.mono height_le surplus_le
  let s := P.targetOrder (card σ)
  have add_le : P.jetOrder + s + 9 ≤ P.atlasSize := by
    (focus have := (P.jetOrder_le_growthScale_zero); have := (P.targetOrder_le_growthScale_two (card σ)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  have W_le : W ≤ Y ^ 2 * γ :=
    calc W ≤ P.precision * ℓ := Z.le_mul_length
      _ ≤ P.atlasSize * ℓ := by
          grw [show P.precision ≤ P.atlasSize by (focus have := (P.precision_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))]
      _ ≤ Y * γ := height_le
      _ ≤ Y ^ 2 * γ := by grw [← Nat.cast_pow, ← Nat.le_self_pow two_ne_zero Y]
  have range : InVanishingRange (.top F) b (s + 1) (P.jetOrder + 1) Y Λ (Y ^ 2 * γ) :=
    inVanishingRange_of_pow_mul_le P.jetOrder.succ_pos Z.nonneg (by omega) (by omega) hR hκ
      (hW.trans W_le)
  have room : 𝒜.width + a ≤ b := Nat.add_le_add_right width_tangentAtlas_le a
  have size : 𝒜.SizeLE Y (Subring.logHouseBall ⊤ Λ) :=
    (sizeLE_tangentAtlas Z.size).mono (le_self_add.trans range.width_mem.2)
  have degree_le : P.jetDegreeBound ≤ Y ^ 2 :=
    calc _ ≤ 2 ^ b :=
          Nat.pow_le_pow_right two_pos (le_add_right (by (focus have := (P.jetOrder_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))))
      _ ≤ Y ^ 2 := by grw [hR, ← Nat.le_self_pow two_ne_zero Y]
  have relation (𝒯 : 𝒜.VanishingChain (P.jetOrder + 1) (s + 1) P.jetDegreeBound) :
      P.jetDegreeBound < 𝒯.p → 𝒯.HasIntegralPolynomial (.point ∘ .inr ∘ e) D :=
    hasIntegralPolynomial_tangentAtlas e (totalDegree_le_of_mem_smallPolysOver <| Z.size ·) 𝒯
  have D_pos : 0 < D := pow_pos (Nat.two_pow_pos _) _
  have low : HasBoundedHeightRelation D (2 * (a * γ)) (Z.point u ∘ .inl ∘ .point ∘ .inr ∘ e) :=
    Atlas.hasBoundedHeightRelation relation large size room degree_le range D_pos le_rfl
  rwa [share_eq] at low
end LargeMinimaBasis
theorem exists_card_eq_forall_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ι → ℝ)
    (hj : j ≤ card ι) : ∃ A : Finset ι, A.card = j ∧ ∀ a ∈ A, ∀ b ∉ A, ℓ a ≤ ℓ b := by
  induction j with
  | zero => exact ⟨∅, by simp⟩
  | succ j ih =>
    obtain ⟨A, rfl, lower⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨c, hc, c_min⟩ := Aᶜ.exists_min_image ℓ (Finset.sdiff_nonempty_of_card_lt_card hj)
    exact ⟨insert c A, Finset.card_insert_of_notMem (Finset.mem_compl.1 hc),
      by grind [Finset.mem_compl]⟩
variable [Fintype σ]
theorem hasShortFamily_of_isShort_tangentBox (coprime : ∀ l, IsPrimeTo (x l) q)
    {y : σ → Unit ⊕ ι ⊕ ι → F} (independent : LinearIndependent F (y · ∘ .inr)) {t : σ → ℝ}
    (short : ∀ s, (tangentBox (ShortTangentParameters.exponentBound P) q f x).IsShort (t s) (y s)) (lt : ∀ s, t s < log q)
    (tangent : ∀ s, y s ∘ .inr ∘ .inr ∈ zariskiTangentSpace (.range f) x) :
    HasShortFamily σ x (zariskiTangentSpace (.range f) x) (∑ s, t s) := by
  let v (s) : ι → F := y s ∘ .inr ∘ .inr
  refine ⟨v, t, ?_, fun s ↦ ⟨tangent s, isShort_comp_inr (short s)⟩, le_rfl⟩
  have zero (s l) : (Sum.elim (0 : ι → F) x) l = 0 → y s (.inr l) = 0 := eq_zero (short s) coprime (lt s)
  let L : (ι → F) →ₗ[F] ι ⊕ ι → F := .mulLeft F (Sum.elim (0 : ι → F) x) ∘ₗ .funLeft F F (Sum.elim id id)
  have image_eq : L ∘ (v · / x) = (y · ∘ .inr) := by
    ext s (l | l)
    · simp [L, zero s (.inl l) rfl]
    · exact mul_div_cancel_of_imp' (zero s (.inr l))
  exact .of_comp L (image_eq ▸ independent)
theorem IsZeroOfBoundedHeight.exists_basis_or_hasShortFamily
    (Z : IsZeroOfBoundedHeight P f x Λ W ℓ) (hj : card σ ≤ (card (ι ⊕ ι))) :
    Nonempty (LargeMinimaBasis P f x Λ W ℓ (card σ)) ∨
      HasShortFamily σ x (zariskiTangentSpace (.range f) x) ℓ := by
  have ℓ_pos := Z.length_pos
  set h := 4 * ∑ l, absLogHeight₁ (x l)
  have h_nonneg : 0 ≤ h := by positivity [sum_absLogHeight₁_nonneg x]
  obtain ⟨q, eq_pow, log_mem, coprime, tangent⟩ := Z.exists_modulus
  obtain ⟨Y, t, det_ne_zero, short, sum_le⟩ := exists_frame_sum_le (ShortTangentParameters.exponentBound P) f coprime
  have independent : LinearIndependent F Y.toRows₂.col :=
    linearIndependent_cols_of_det_ne_zero det_ne_zero
  obtain ⟨S, card_S, shortest⟩ : ∃ S : Finset _, S.card = card σ ∧ ∀ a ∈ S, ∀ a' ∉ S, t a ≤ t a' :=
    exists_card_eq_forall_le t hj
  have le_sum (a) (mem : a ∈ S) : t a ≤ ∑ a ∈ S, t a + (card (ι ⊕ ι)) * h := by
    have lower (b) : -h ≤ t b := neg_le_of_isShort (short b) coprime (independent.ne_zero b)
    grw [← S.card_le_univ]
    linarith [Finset.add_le_sum_add_card_mul (fun b _ ↦ lower b) mem]
  let L := ℓ + (card (ι ⊕ ι)) * h
  have L_le : L ≤ W := by linarith [Z.length_le, Z.div_le]
  obtain long | total_le := le_total ℓ (∑ a ∈ S, t a)
  ·
    obtain ⟨s, t_le, key : s.coeffBound + P.M * ℓ ≤ P.M * ∑ a, t a + L⟩ :=
      exists_frameLengths ℓ_pos card_S shortest long le_sum
    have minkowski : P.M * ∑ a, t a ≤ P.M * placeAverage (localLogCovolume (ShortTangentParameters.exponentBound P) q (Sum.elim (0 : ι → F) x)) + W := by
      have error_le : P.M * ((ShortTangentParameters.exponentBound P) ^ 2 + ((card (ι ⊕ ι)) + 2) ^ 2) * logDegreeRootDiscr F ≤ W :=
        mod_cast Z.mul_logDegreeRootDiscr_le <| by
          (focus have := (P.card_le_growthScale_zero); have := (P.degree_le_growthScale_zero false); have := (P.exponentBound_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega)))
      grw [sum_le, mul_add, ← mul_assoc, error_le]
    exact .inl ⟨{ Z, s with
      q, coprime, eq_pow, log_mem, frame := Y, det_ne_zero
      isShort k := (short k).mono (t_le k)
      coeffBound_le := by grw [key, minkowski, L_le, add_assoc, two_mul] }⟩
  obtain ⟨ε, rfl⟩ : ∃ ε : σ ↪ ι ⊕ ι, Finset.univ.map ε = S :=
    Function.Embedding.exists_of_card_eq_finset card_S.symm
  have each_le (s) : t (ε s) ≤ L := by linarith [le_sum (ε s) (by simp)]
  have lt (s) : t (ε s) < log q := by linarith [each_le s, log_mem.1, Z.heightBound_pos]
  have height_le (s o) : absLogHeight₁ (Y.col (ε s) o) ≤ W / (card ι + 1) ^ 3 := by
    grw [absLogHeight₁_le_of_isShort ((short (ε s)).mono (each_le s)) coprime (by positivity)]
    linarith [Z.length_le]
  have congruent (s) : Y.col (ε s) ∘ .inr ∘ .inr ∈ zariskiTangentSpace (.range f) x :=
    tangent _ (fun _ ↦ height_le s _) (isTangentModulo_of_isShort (short (ε s)) coprime (lt s))
  have family : HasShortFamily σ x (zariskiTangentSpace (.range f) x) (∑ s, t (ε s)) :=
    hasShortFamily_of_isShort_tangentBox coprime (y := (Y.col <| ε ·))
      (independent.comp ε ε.injective) (fun s ↦ short (ε s)) lt congruent
  exact .inr (family.mono (by rwa [Finset.sum_map] at total_le))
end LogTangent
end
end


-- New.Vojta.TangentVectors.Main
section
open MvPolynomial NumberField WittVanishing Real Fintype Module Function Size
namespace LogTangent
variable {F ι τ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype τ]
  {x : ι → F} {n g L B R κ : ℕ} {Λ ℓ : ℝ}
namespace ShortTangentParameters
variable (P : ShortTangentParameters ι)
theorem width_one_pow_le (hH : P.H ≤ P.logJetOrder) :
    P.width 1 ^ 18 ≤ 2 ^ (2 ^ 120 * ((card ι + 1) * P.logJetOrder)) := by
  set E := (card ι + 1) * P.logJetOrder
  have r_le : P.exponentBound ≤ 2 ^ P.logJetOrder * 2 ^ P.logJetOrder :=
    Nat.mul_le_mul_right _ (hH.trans Nat.lt_two_pow_self.le)
  have base_le : (P.exponentBound ^ 3) ^ (card ι + 1) ≤ 2 ^ (6 * E) := by
    grw [r_le]
    exact le_of_eq (by ring)
  have size_le : P.atlasSize ≤ ((P.exponentBound ^ 3) ^ (card ι + 1)) ^ 2 ^ 111 :=
    P.growthScale_le_pow 10
  have le_sq : P.width 1 ≤ P.atlasSize ^ 2 := by
    change P.atlasSize + 8 ^ 3 ≤ _
    nlinarith only [show 8 ^ 3 ≤ P.atlasSize by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega))]
  calc _ ≤ 2 ^ (6 * E * (2 ^ 111 * (2 * 18))) := by
        grw [le_sq, size_le, base_le, ← pow_mul, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ (2 ^ 120 * E) := Nat.pow_le_pow_right two_pos (by linarith)
theorem atlasSize_mul_le {j : ℕ} (hΛ : 0 ≤ Λ) (hR : 2 ≤ R) (hκ : P.width j ^ 18 ≤ κ) :
    P.atlasSize * (Λ + logDegreeRootDiscr F) ≤ R ^ κ * (Λ + degreeDiscrError F κ) := by
  set b := P.width j
  have two_le : 2 ≤ b := le_add_right (P.growthScale.two_le 10)
  have le_κ : b * 18 ≤ κ := (Nat.mul_le_pow (by omega) 18).trans hκ
  have size_le : P.atlasSize ≤ R ^ b := le_self_add.trans (Nat.lt_pow_self hR : b < _).le
  calc _ ≤ R ^ b * (Λ + logDegreeRootDiscr F) :=
        mul_le_mul_of_nonneg_right (mod_cast size_le) (by positivity [one_le_logDegreeRootDiscr F])
    _ ≤ _ := pow_mul_add_logDegreeRootDiscr_le hΛ hR (by omega)
end ShortTangentParameters
theorem exists_shortTangentParameters (card_le : card ι ≤ n) (hn : 0 < n) (hB : 0 < B)
    (g_pos : 0 < g) (hg : g ≤ 2 ^ (2 ^ L * n)) : ∃ P : ShortTangentParameters (ι ⊕ ι), P.H = g ∧
      8 * B * (card ι + 1) ^ 5 ≤ P.precision ∧ n ≤ P.logJetOrder ∧
      P.logJetOrder ≤ 10 ^ 9 * B ^ 2 * n ^ 12 * (L + 1) := by
  let k := 8 * B * (n + 1) ^ 5
  have le_k : 8 * (n + 1) ≤ k := Nat.le_of_dvd (by positivity) ⟨B * (n + 1) ^ 4, by ring⟩
  have k_le : k ≤ 8 * B * (2 * n) ^ 5 := by grw [← show n + 1 ≤ 2 * n by omega]
  have N_le : card (ι ⊕ ι) + 1 ≤ 3 * n := by grind [card_sum]
  have g_le : g ≤ 2 ^ (2 ^ L * k) := hg.trans (by grw [show n ≤ k by omega])
  obtain ⟨P, hH, hk, l_le⟩ :=
    ShortTangentParameters.exists_logJetOrder_le (κ := ι ⊕ ι) g_pos g_le (by grind [card_sum])
  refine ⟨P, hH, by grw [card_le, hk], ?_, ?_⟩
  ·
    calc n ≤ P.precision := by omega
      _ ≤ P.logJetOrder := P.mul_le_logJetOrder.trans' (by lia)
  · calc P.logJetOrder ≤ 1000 * k ^ 2 * (card (ι ⊕ ι) + 1) ^ 2 * (L + 1) := l_le
      _ ≤ 1000 * (8 * B * (2 * n) ^ 5) ^ 2 * (3 * n) ^ 2 * (L + 1) := by gcongr
      _ ≤ _ := by lia
theorem add_mul_sum_absLogHeight₁_le (hB : 0 < B) (hℓ : 0 ≤ ℓ)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ) :
    ℓ + (card (ι ⊕ ι) + 2) * (4 * ∑ l, absLogHeight₁ (x l)) ≤ 8 * (card ι + 1) ^ 2 * (B * ℓ) := by
  set n := card ι
  set J := B * ℓ
  have ℓ_le : ℓ ≤ J := le_mul_of_one_le_left hℓ (mod_cast hB)
  have sum_le : ∑ l, absLogHeight₁ (x l) ≤ n * J := by
    grw [height_le]
    simp [n]
  calc _ ≤ J + (n + n + 2) * (4 * (n * J)) := by grw [sum_le, ℓ_le, card_sum, Nat.cast_add]
    _ ≤ _ := by nlinarith [n.cast_nonneg (α := ℝ)]
theorem pos_of_pow_mul_le (hΛ : 0 ≤ Λ) (hR : 2 ≤ R)
    (hJ : R ^ κ * (Λ + degreeDiscrError F κ) ≤ B * ℓ) : 0 < B ∧ 0 < ℓ :=
  have J_pos : 0 < B * ℓ := hJ.trans_lt' (by positivity [one_le_degreeDiscrError F κ])
  have ℓ_pos : 0 < ℓ := pos_of_mul_pos_right J_pos B.cast_nonneg
  ⟨Nat.cast_pos.1 (pos_of_mul_pos_left J_pos ℓ_pos.le), ℓ_pos⟩
variable [HasSmallInterpolants F] (hΛ : 0 ≤ Λ) {C : Set F}
  (hC : C ⊆ algebraMap (𝓞 F) F '' Subring.logHouseBall ⊤ Λ)
include hΛ hC
theorem hasBoundedHeightRelation_or_hasShortFamily_of_parameters [Nonempty τ] (e : τ ↪ ι)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ) {P : ShortTangentParameters (ι ⊕ ι)}
    (hk : 8 * B * (card ι + 1) ^ 5 ≤ P.precision) (hR : 2 ≤ R)
    (hκ : P.width (card τ) ^ 18 ≤ κ) (hJ : R ^ κ * (Λ + degreeDiscrError F κ) ≤ B * ℓ) :
    HasBoundedHeightRelation (P.relationDegree (card τ)) (ℓ / R) (x ∘ e) ∨
      HasShortFamily τ x (relationTangentSpace P.H x C) ℓ := by
  classical
  obtain ⟨f, size, root, cuts⟩ := exists_tangentSpace_le
    (R := smallPolysOver P.H ((⊤ : Subring (𝓞 F)).logHouseBall Λ) ι) zero_mem_smallPolyValues x
  have tangent : zariskiTangentSpace (.range f) x ≤ relationTangentSpace P.H x C := fun δ mem ↦
    relationTangentSpace_anti le_rfl hC (mem_relationTangentSpace_image.2 (cuts mem))
  let W := P.precision * ℓ
  obtain ⟨B_pos, ℓ_pos⟩ : 0 < B ∧ 0 < ℓ := pos_of_pow_mul_le hΛ hR hJ
  have B_le : B ≤ P.precision :=
    hk.trans' (Nat.le_of_dvd (by positivity) ⟨8 * (card ι + 1) ^ 5, by ring⟩)
  have le_W : B * ℓ ≤ W := by grw [B_le]
  have length_le :
      (card ι + 1) ^ 3 * (ℓ + (card (ι ⊕ ι) + 2) * (4 * ∑ l, absLogHeight₁ (x l))) ≤ W := by
    unfold W
    grw [add_mul_sum_absLogHeight₁_le B_pos ℓ_pos.le height_le, ← hk]
    exact le_of_eq (by push_cast; ring)
  have threshold : R ^ κ * (Λ + degreeDiscrError F κ) ≤ W := hJ.trans le_W
  have point : IsZeroOfBoundedHeight P f x Λ W ℓ :=
    { nonneg := hΛ, size, root, le_mul_length := le_rfl
      large := (P.atlasSize_mul_le hΛ hR hκ).trans threshold
      length_le := (le_div_iff₀' (by positivity)).2 length_le }
  obtain ⟨⟨Z⟩⟩ | family :=
    point.exists_basis_or_hasShortFamily (card_le_of_embedding (e.trans .inr))
  · exact .inl (Z.hasBoundedHeightRelation e hR hκ threshold)
  · exact .inr (family.mono le_rfl tangent)
theorem hasBoundedHeightRelation_or_hasShortFamily (e : τ ↪ ι) (card_le : card ι ≤ B)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ) (g_pos : 0 < g) (hg : g ≤ 2 ^ 2 ^ L)
    (hκ : 2 ^ 2 ^ ((8 * B) ^ 20 * (L + 1)) ≤ κ) (hR : 2 ≤ R)
    (hJ : R ^ κ * (Λ + degreeDiscrError F κ) ≤ B * ℓ) :
    HasBoundedHeightRelation κ (ℓ / R) (x ∘ e) ∨
      HasShortFamily τ x (relationTangentSpace g x C) ℓ := by
  obtain ⟨B_pos, ℓ_pos⟩ : 0 < B ∧ 0 < ℓ := pos_of_pow_mul_le hΛ hR hJ
  obtain _ | _ := isEmpty_or_nonempty τ
  · exact .inr ⟨0, 0, linearIndependent_empty_type, isEmptyElim, by simpa using ℓ_pos.le⟩
  obtain ⟨P, rfl, hk, -, l_le⟩ := exists_shortTangentParameters (L := L) card_le B_pos B_pos g_pos
    (by grw [hg, ← Nat.le_mul_of_pos_right _ B_pos])
  have exponent_le : P.logJetOrder * 5 ≤ (8 * B) ^ 20 * (L + 1) :=
    calc _ ≤ 8 ^ 20 * B ^ 14 * (L + 1) := by linarith [l_le, (B ^ 14 * (L + 1)).zero_le]
      _ ≤ _ := by grw [mul_pow, Nat.pow_le_pow_right B_pos (show 14 ≤ 20 by omega)]
  have le_κ : P.width (card τ) ^ 18 ≤ κ :=
    calc _ ≤ 2 ^ (2 ^ P.logJetOrder) ^ 5 := P.width_pow_le (card_le_of_embedding (e.trans .inr))
      _ ≤ κ := by grw [← pow_mul, exponent_le, hκ]
  set D := P.relationDegree (card τ)
  have degree_le : D ≤ κ :=
    calc D ≤ ((D + 1) ^ (card τ + 2)) ^ 3 := by
          grw [← pow_mul, ← Nat.le_self_pow (by omega), ← D.le_add_right 1]
      _ ≤ P.width (card τ) := le_add_self
      _ ≤ κ := (Nat.le_self_pow (by omega) _).trans le_κ
  exact (hasBoundedHeightRelation_or_hasShortFamily_of_parameters hΛ hC e height_le hk
    hR le_κ hJ).imp_left (·.mono degree_le le_rfl)
omit hΛ hC in
theorem exists_ne_zero_isShort (card_le : card ι ≤ g)
    (hκ : 2 ^ (2 ^ 160 * B ^ 2 * g ^ 13) ≤ κ) (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ)
    (hJ : 2 ^ κ * degreeDiscrError F κ ≤ B * ℓ) {l : ι} (lt_height : ℓ < absLogHeight₁ (x l)) :
    ∃ u ∈ relationTangentSpace g x, u ≠ 0 ∧ IsShort x ℓ u := by
  have hB : 0 < B := (pos_of_pow_mul_le (Λ := 0) (R := 2) le_rfl le_rfl (by simpa using hJ)).1
  have g_pos : 0 < g := (card_pos_iff.2 ⟨l⟩).trans_le card_le
  obtain ⟨P, hH, hk, le_l, l_le⟩ := exists_shortTangentParameters (L := 0) card_le g_pos hB g_pos
    (by simpa using g.lt_two_pow_self.le)
  have exponent_le : (card (ι ⊕ ι) + 1) * P.logJetOrder ≤ 3 * g * (10 ^ 9 * B ^ 2 * g ^ 12) :=
    Nat.mul_le_mul (by grind [card_sum]) (by simpa using l_le)
  have H_le : P.H ≤ P.logJetOrder := hH.trans_le le_l
  have le_κ : P.width 1 ^ 18 ≤ κ := (P.width_one_pow_le H_le).trans <|
    hκ.trans' <| Nat.pow_le_pow_right two_pos (by lia)
  have no_relation : ¬HasBoundedHeightRelation 1 (ℓ / 2) fun _ : Unit ↦ x l := fun relation ↦ by
    linarith [relation.absLogHeight₁_le]
  have family : HasShortFamily Unit x (relationTangentSpace g x) ℓ := hH ▸
    (hasBoundedHeightRelation_or_hasShortFamily_of_parameters (hΛ := le_rfl)
      (Set.empty_subset _) (.punit l)
      height_le hk (hR := le_rfl) le_κ (by simpa)).resolve_left no_relation
  obtain ⟨u, t, independent, short, sum_le⟩ := family
  exact ⟨u (), (short ()).1, fun zero ↦ independent.ne_zero () (by simp [zero, div_eq_mul_inv]),
    (short ()).2.mono (by simpa using sum_le)⟩
end LogTangent
end

-- New.Vojta.TangentVectors.OffHypersurfaces
section
open MvPolynomial NumberField IsDedekindDomain LogTangent Module Growth Size Fintype
open Subring (logHouseBall)
namespace LogTangent
variable {F ι κ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ] {σ ρ : GrowthScale}
  {s t i : ℕ} {H h : ℝ} {x : ι → F}
theorem relationTangentSpace_houseBall_le (few : card ι ≤ ρ i) (error : degreeDiscrError F 1 ≤ H) :
    relationTangentSpace (ρ (i + 2)) x
        (algebraMap (𝓞 F) F '' logHouseBall ⊤ (ρ.exp 2 (i + 6) * H)) ≤
      relationTangentSpace (ρ i) x (numbersOfHeightLE F H) := fun e he P small zero ↦ by
  have one_le : 1 ≤ H := (one_le_degreeDiscrError ..).trans error
  have coeff_le (a) : absLogHeight₁ (P.coeff a) ≤ ρ.exp 2 (i + 4) * H :=
    absLogHeight₁_le_two_pow_mul_of_mem_smallPolyRoots
      (mem_smallPolyRoots_of_mem_smallPolyValues
        (coeff_mem_smallPolyValues small a)) one_le fun _ ↦ id
  have factor : (ρ i + 1) ^ card ι * 2 ^ ρ (i + 4) + 8 ≤ 2 ^ ρ (i + 6) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); apply GrowthScale.le_two_pow_of_le; refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num))
  have house_le := calc (ρ i + 1) ^ card ι * (ρ.exp 2 (i + 4) * H) + logDegreeRootDiscr F
    _ ≤ ((ρ i + 1) ^ card ι * ρ.exp 2 (i + 4) + 8) * H := by
      linarith [logDegreeRootDiscr_le_mul_degreeDiscrError F one_pos]
    _ ≤ ρ.exp 2 (i + 6) * H := mul_le_mul_of_nonneg_right (mod_cast factor) (by linarith)
  obtain ⟨c, ne, size⟩ := exists_C_mul_mem_smallPolysOver (g := ρ (i + 2))
    (totalDegree_le_of_mem_smallPolysOver small) coeff_le (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) house_le
  have tangent : derivAlong x e (C c * P) = 0 := he _ size (by rw [map_mul, zero, mul_zero])
  simpa [derivAlong_mul, ne] using tangent
theorem hasSmallRelation_of_hasBoundedHeightRelation {y : κ → F} (few : card κ ≤ ρ i)
    (relation : HasBoundedHeightRelation (ρ i) H y) :
    HasSmallRelation (ρ (i + 2)) (numbersOfHeightLE F H) y := by
  obtain ⟨P, ne, degree_le, coeff_le, zero⟩ := relation
  exact ⟨P, mem_smallPolysOver_of_coeff (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) degree_le
    fun m ↦ mem_smallPolyValues_of_mem (coeff_le m), ne, zero⟩
variable [WittVanishing.HasSmallInterpolants F]
theorem hasShortFamily_of_not_hasSmallRelation {a r L : ℕ} (pos : 0 < a) (count : card ι ≤ a)
    (few : card ι ≤ ρ i) (size_le : ρ (i + 2) ≤ tower 2 L)
    (degree : tower 2 ((8 * a ^ 2) ^ 20 * (L + 1)) ≤ ρ r) (le_r : i ≤ r) (r_le : r ≤ t)
    (error : degreeDiscrError F (ρ t) ≤ H) (large : ρ.exp 2 (t + 9) * H ≤ h)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ a * h) (j : κ ↪ ι)
    (generic : ¬ HasSmallRelation (ρ (r + 2)) (numbersOfHeightLE F (h / ρ.exp 2 t)) (x ∘ j)) :
    HasShortFamily κ x (relationTangentSpace (ρ i) x (numbersOfHeightLE F H)) (h / a) := by
  have error_le {b} (hb : b ≤ ρ t) : degreeDiscrError F b ≤ H :=
    (degreeDiscrError_mono F hb).trans error
  have H_nonneg : 0 ≤ H := by linarith [one_le_degreeDiscrError F (ρ t)]
  have h_nonneg : 0 ≤ h := large.trans' (by positivity)
  let Λ := ρ.exp 2 (i + 6) * H
  have tangent : relationTangentSpace (ρ (i + 2)) x (algebraMap _ F '' logHouseBall ⊤ Λ) ≤
      relationTangentSpace (ρ i) x (numbersOfHeightLE F H) :=
    relationTangentSpace_houseBall_le few (error_le (ρ.one_le t))
  let J := h / a
  have one_le : (1 : ℝ) ≤ a := mod_cast pos
  have mul_eq : a * h = (a ^ 2 : ℕ) * J := by simp [J, field]
  have factor : (2 ^ ρ t) ^ ρ r * (2 ^ ρ (i + 6) + 1) ≤ 2 ^ ρ (t + 9) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  have threshold := calc ρ.exp 2 t ^ ρ r * (Λ + degreeDiscrError F (ρ r))
    _ ≤ ρ.exp 2 t ^ ρ r * (ρ.exp 2 (i + 6) + 1) * H := by
      grw [error_le (ρ.mono r_le), mul_assoc, add_one_mul]
    _ ≤ ρ.exp 2 (t + 9) * H := mul_le_mul_of_nonneg_right (mod_cast factor) H_nonneg
    _ ≤ (a ^ 2 : ℕ) * J := by grw [large, ← mul_eq, ← one_le, one_mul]
  have card_le : card ι ≤ a ^ 2 := count.trans (Nat.le_self_pow two_ne_zero a)
  have alternative : HasBoundedHeightRelation (ρ r) (J / ρ.exp 2 t) (x ∘ j) ∨ HasShortFamily κ x
      (relationTangentSpace (ρ (i + 2)) x (algebraMap _ F '' logHouseBall ⊤ Λ)) J :=
    hasBoundedHeightRelation_or_hasShortFamily (hΛ := by positivity) subset_rfl j card_le
      (height_le := by rwa [← mul_eq]) (g_pos := ρ.one_le _) (hg := size_le) (hκ := degree)
      (hR := (ρ.exp 2).two_le t) (hJ := threshold)
  obtain relation | family := alternative
  ·
    have share : J / ρ.exp 2 t ≤ h / ρ.exp 2 t :=
      div_le_div_of_nonneg_right (div_le_self h_nonneg one_le) (by positivity)
    have κ_le : card κ ≤ ρ r := by grw [card_le_of_embedding j, few, ρ.mono le_r]
    exact absurd (hasSmallRelation_of_hasBoundedHeightRelation κ_le
      (relation.mono le_rfl share)) generic
  · exact family.mono le_rfl tangent
theorem exists_isShort_det_ne_zero_of_not_hasSmallRelation [DecidableEq κ] (hσ : σ.Absorbs id)
    (count : card ι ≤ σ s) (le : s + 32 ≤ t) (error : degreeDiscrError F (σ t) ≤ H)
    (large : σ (t + 60) * H ≤ h) (height_le : ∀ l, absLogHeight₁ (x l) ≤ σ s * h) (j : κ ↪ ι)
    (generic : ¬ HasSmallRelation (σ (s + 32)) (numbersOfHeightLE F (h / σ t)) (x ∘ j))
    (root : ∀ l, x l ∈ smallPolyRoots (σ s) (numbersOfHeightLE F H ∪ .range (x ∘ j))) :
    ∃ (u : κ → ι → F) (ℓ : κ → ℝ),
      (∀ b, u b ∈ relationTangentSpace (σ s) x (numbersOfHeightLE F H)) ∧
      (Matrix.of fun b ↦ u b ∘ j).det ≠ 0 ∧ (∀ b, IsShort x (ℓ b) (u b)) ∧ ∑ b, ℓ b ≤ h / σ s := by
  let i := s + 2
  let r := s + 30
  have H_nonneg : 0 ≤ H := by linarith [one_le_degreeDiscrError F (σ t)]
  have le_i : σ s ≤ σ i := σ.mono le_self_add
  have exponent_le : (8 * σ s ^ 2) ^ 20 * (σ (s + 4) + 1) ≤ σ (s + 26) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  have degree : tower 2 ((8 * σ s ^ 2) ^ 20 * (σ (i + 2) + 1)) ≤ σ r := hσ.tower_le exponent_le 2
  have exp_le : σ.exp 2 (t + 9) ≤ σ (t + 60) :=
    calc 2 ^ σ (t + 9) ≤ σ (t + 11) := hσ.le_of_le_two_pow le_rfl
      _ ≤ _ := σ.mono (by omega)
  have lower : numbersOfHeightLE F (h / σ.exp 2 t) ⊆ numbersOfHeightLE F (h / σ t) := fun _ low ↦
    low.trans (div_le_div_of_nonneg_left (large.trans' (by positivity)) (σ.cast_pos t)
      (mod_cast (σ.exp 2).dim_le_size t))
  have no_relation : ¬ HasSmallRelation (σ (r + 2)) (numbersOfHeightLE F (h / σ.exp 2 t)) (x ∘ j) :=
    fun relation ↦ generic (relation.mono le_rfl lower)
  have exp_large : σ.exp 2 (t + 9) * H ≤ h := by grw [exp_le, large]
  let T := relationTangentSpace (σ i) x (numbersOfHeightLE F H)
  obtain ⟨u, ℓ, independent, mem, total⟩ : HasShortFamily κ x T (h / σ s) :=
    hasShortFamily_of_not_hasSmallRelation (σ.one_le s) count (few := count.trans le_i)
      (size_le := le_tower 2 _) degree (le_r := by omega) (r_le := by omega) error exp_large
      height_le j no_relation
  have tangent (b) : u b ∈ T := (mem b).1
  replace independent : LinearIndependent F u :=
    .of_comp (.mulRight F x⁻¹) (by simpa [div_eq_mul_inv] using! independent)
  have spanned : .span F (.range u) ≤ T := Submodule.span_le.2 (Set.range_subset_iff.2 tangent)
  have entries : LinearIndependent F (LinearMap.funLeft F F j ∘ u) :=
    independent.map_injOn _ ((injOn_funLeft_relationTangentSpace root).mono spanned)
  have det_ne : (Matrix.of fun b ↦ u b ∘ j).det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row entries)
  exact ⟨u, ℓ, fun b ↦ relationTangentSpace_anti le_i le_rfl (tangent b), det_ne,
    fun b ↦ (mem b).2, total⟩
end LogTangent
end
