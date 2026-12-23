import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M011
import Conjectures.Erdos.MerelAllDimensions.M012
import Conjectures.Erdos.MerelAllDimensions.M045

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Model.Geodesic.RandomPoint
section
abbrev sourceTypeUp1000.{u} {α : Sort u} (_ : α) : Sort u := α
open Filter MeasureTheory Real
section
namespace Tensor
end Tensor
open Tensor
variable {K : Type} [ValuedSeminormedRing K] {P : Type}
open scoped Pointwise in
theorem Tensor.IsAsympRestriction.of_outcomes {W Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {diag : P → W} {ev : Ω → W → P} {s : TensorClass K P} {x δ B C}
    (h : IsAsympRestriction δ {(.push diag s, x)} B) (undo : ∀ ω, ev ω ∘ diag = id)
    (read : ∀ q ∈ B, ∃ y, Integrable y μ ∧ ∫ ω, y ω ∂μ = q.2 ∧
      (∀ ω, (q.1.push (ev ω), y ω) ∈ C) ∧ (Set.range fun ω => (q.1.push (ev ω), y ω)).Finite) :
    IsAsympRestriction δ {(s, x)} C := by
  obtain ⟨Z, subset, hZ, h⟩ := h.exists_finite
  choose! y integrable eq mem finite using fun q (hq : q ∈ Z) => read q (subset hq)
  let outcomes := ⋃ q ∈ Z, Set.range fun ω => (q.1.push (ev ω), y q ω)
  suffices placed : ∀ k : ℕ, ∀ b ∈ k • Z, ∃ ω, ∃ z ≤ b.2, (b.1.push (ev ω), z) ∈ k • outcomes by
    have approximated : IsAsympRestriction δ {(s.push id, x)} outcomes :=
      h.reposition (hZ.biUnion finite) fun k b hb =>
        have ⟨ω, evaluated⟩ := placed k b hb
        ⟨ev ω, undo ω, evaluated⟩
    have valid : outcomes ⊆ C := Set.iUnion₂_subset fun q hq => Set.range_subset_iff.2 (mem q hq)
    simpa using approximated.mono valid
  intro k b hb
  obtain ⟨q, hq, rfl⟩ := Set.mem_nsmul_iff_sum.1 hb
  obtain ⟨ω, le⟩ : ∃ ω, ∑ l, y (q l) ω ≤ (∑ l, q l).2 := by
    have each (l) (_ : l ∈ Finset.univ) : Integrable (y (q l)) μ := integrable _ (hq l)
    simpa [integral_finsetSum _ each, eq, hq, Prod.snd_sum] using
      exists_le_integral (integrable_finsetSum _ each)
  have product : ∑ l, ((q l).1.push (ev ω), y (q l) ω) ∈ k • outcomes :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => Set.mem_biUnion (hq l) ⟨ω, rfl⟩, rfl⟩
  exact ⟨ω, _, le, by simpa [← prod_mk_sum, Prod.fst_sum] using product⟩
abbrev Tensor.RandomPoint (P : Type) : Type := SimpleFunc (Set.Ico (0 : ℝ) 1) P
noncomputable local instance Tensor.srcUp10001 : sourceTypeUp1000 (@Measure.Subtype.measureSpace) := @Measure.Subtype.measureSpace
namespace Tensor.RandomPoint
instance : IsProbabilityMeasure (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  ⟨by simp [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet]⟩
def of (p : P) : RandomPoint P := .const _ p
@[simp] theorem of_apply (p : P) (ω) : of p ω = p := rfl
noncomputable def along (a b : P) (r : ℝ) : RandomPoint P :=
  .piecewise {ω | ω.1 < r} (by measurability) (of b) (of a)
theorem along_apply (a b : P) (r ω) : along a b r ω = if ω.1 < r then b else a := by
  simp [along, Set.piecewise]
@[simp] theorem along_zero (a b : P) : along a b 0 = of a :=
  SimpleFunc.ext fun ⟨_, nonneg, _⟩ => by simp [along_apply, nonneg]
@[simp] theorem along_one (a b : P) : along a b 1 = of b :=
  SimpleFunc.ext fun ⟨_, _, lt_one⟩ => by simp [along_apply, lt_one]
@[simp] theorem along_self (a : P) (r) : along a a r = of a := SimpleFunc.piecewise_same ..
@[simp] theorem integrable (x : RandomPoint ℝ) : Integrable x := x.integrable_of_isFiniteMeasure
theorem integral_along (s t : ℝ) {r} (hr : r ∈ Set.Icc 0 1) :
    ∫ ω, along s t r ω = (1 - r) * s + r * t := by
  classical
  let A : Set (Set.Ico (0 : ℝ) 1) := (↑) ⁻¹' Set.Iio r
  have hA : MeasurableSet A := by measurability
  have chance : volume.real A = r := by
    simp [A, measureReal_def, volume_preimage_coe, Set.inter_comm, hr.1, hr.2]
  calc _ = (∫ _ in A, t) + ∫ _ in Aᶜ, s :=
        integral_piecewise hA integrableOn_const integrableOn_const
    _ = _ := by simp [chance, probReal_compl_eq_one_sub hA, add_comm]
end Tensor.RandomPoint
section
namespace Tensor.Functional
end Tensor.Functional
open Tensor.Functional
open RandomPoint
variable {F : Functional K P} {r u w : ℝ}
variable (F) in
structure Tensor.Functional.IsMeanExtension (G : Functional K (RandomPoint P)) : Prop where
  comap_eq : G.comap of = F
  le_exp_mean (a) (x : RandomPoint ℝ) : (∀ ω, F.comap (· ω) a ≤ exp (x ω)) → G a ≤ exp (∫ ω, x ω)
theorem Tensor.TensorClass.finite_range_push (a : TensorClass K (RandomPoint P)) :
    (Set.range fun ω => a.push (· ω)).Finite := by
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  have places : (Set.range fun ω (X : Q) => X.1 ω).Finite :=
    (Set.Finite.pi' fun X : Q => X.1.finite_range).subset (by grind)
  simpa only [TensorClass.push_push, ← Set.range_comp, Function.comp_def] using
    places.image (TensorClass.push · (classOf T.partitions T.weight))
variable (F) in
def Tensor.Functional.meanLogBounds : AddSubmonoid (TensorClass K (RandomPoint P) × ℝ) where
  carrier :=
    {q | ∃ x : RandomPoint ℝ, ∫ ω, x ω = q.2 ∧ ∀ ω, (q.1.push (· ω), x ω) ∈ F.logBounds}
  zero_mem' := ⟨0, by simp⟩; add_mem'
    | ⟨x, eq, le⟩, ⟨y, eq', le'⟩ => ⟨x + y, by simp [integral_add, eq, eq'], fun ω => by
      simpa using add_mem (le ω) (le' ω)⟩
theorem Tensor.Functional.le_exp_of_rel_meanLogBounds {b : TensorClass K P} {x}
    (cost : (Tensor.IsAsympRestriction 0 {(b.push of, x)} F.meanLogBounds)) : F b ≤ exp x := by
  suffices rel : (Tensor.IsAsympRestriction 0 {(b, x)} F.logBounds) from (F.isAsympMonotone.le_exp rel fun _ bound => bound :)
  refine cost.of_outcomes volume (ev := fun ω X => X ω) (fun _ => rfl)
    fun ⟨a, _⟩ ⟨y, mean, bound⟩ => ⟨y, y.integrable, mean, bound, ?_⟩
  exact (a.finite_range_push.prod y.finite_range).subset (Set.range_pair_subset ..)
variable (F) in
theorem Tensor.Functional.exists_isMeanExtension : ∃ G, F.IsMeanExtension G := by
  have const {a x} (h : ∀ ω, F.comap (· ω) a ≤ exp x) : (a, x) ∈ F.meanLogBounds :=
    ⟨of x, by simp, h⟩
  have finite (a : TensorClass K (RandomPoint P)) : ∃ x, (Tensor.IsAsympRestriction 0 {(a, x)} F.meanLogBounds) := by
    obtain ⟨b, upper⟩ : BddAbove (F '' Set.range fun ω => a.push (· ω)) :=
      (a.finite_range_push.image F).bddAbove
    have le (ω) : F.comap (· ω) a ≤ b := upper ⟨_, ⟨ω, rfl⟩, rfl⟩
    exact ⟨log b, isAsympRestriction_of_mem (const fun ω => (le ω).trans (le_exp_log b))⟩
  have old (q) (le : q ∈ F.logBounds) : (.push of q.1, q.2) ∈ F.meanLogBounds :=
    const (by simpa [Function.comp_def])
  have least (b x) : (Tensor.IsAsympRestriction 0 {(.push of b, x)} F.meanLogBounds) → F b ≤ exp x := le_exp_of_rel_meanLogBounds
  obtain ⟨G, obeys, keeps⟩ : ∃ G : Functional K (RandomPoint P),
      F.meanLogBounds ≤ G.logBounds ∧ ∀ b, G (b.push of) = F b :=
    F.exists_comp_eq finite (TensorClass.push of) old least
  exact ⟨G, {
    comap_eq := DFunLike.ext _ _ keeps
    le_exp_mean a x h := obeys (x := (a, _)) ⟨x, rfl, h⟩ }⟩
namespace Tensor.Functional.IsMeanExtension
variable {G : Functional K (RandomPoint P)} (hG : F.IsMeanExtension G)
include hG
theorem dist_of (a b : P) : G.dist (of a) (of b) = F.dist a b := by rw [← hG.comap_eq, dist_comap]
theorem dist_le_mean {X Y} {x : RandomPoint ℝ} (h : ∀ ω, F.dist (X ω) (Y ω) ≤ x ω) :
    G.dist X Y ≤ ∫ ω, x ω := by
  have bound : G (.wire K X Y) ≤ exp (∫ ω, (log 2 • x) ω) :=
    hG.le_exp_mean _ _ (by simpa [mul_comm (log 2), log_pos] using h)
  simpa [integral_mul_const, mul_comm (log 2), log_pos] using bound
theorem comap_along_le (hr : r ∈ Set.Icc 0 1) {V : Type} {a c : V → P} {x s t}
    (ha : F.comap a x ≤ exp s) (hc : F.comap c x ≤ exp t) :
    G.comap (fun v => along (a v) (c v) r) x ≤ exp ((1 - r) * s + r * t) := by
  rw [← integral_along s t hr]
  refine hG.le_exp_mean (.push _ x) _ fun ω => ?_
  by_cases ω.1 < r <;> simp [along_apply, Function.comp_def, *]
theorem dist_along_le (hu : u ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (q a b : P) :
    G.dist (along q a u) (along q b w) ≤ 2 * F.dist a b + |w * F.dist q b - u * F.dist q a| := by
  wlog le : u ≤ w generalizing u w a b
  · rw [G.dist_comm, F.dist_comm a, abs_sub_comm]
    exact this hw hu b a (le_of_not_ge le)
  calc _ ≤ ∫ ω, (along 0 (F.dist a b - F.dist q b) u + along 0 (F.dist q b) w) ω := by
        refine hG.dist_le_mean fun ω => ?_
        simp only [add_apply, along_apply]
        grind [dist_self]
    _ = u * (F.dist a b - F.dist q b) + w * F.dist q b := by
        simp [integral_add, integral_along, hu, hw]
    _ ≤ _ := by
        grw [← le_abs_self]
        nlinarith [F.dist_triangle q b a, F.dist_comm a b, F.dist_nonneg a b, hu.1, hu.2]
theorem isBetween_along (hr : r ∈ Set.Icc 0 1) (a b : P) :
    G.IsBetween r (of a) (along a b r) (of b) := by
  have left : G.dist (of a) (along a b r) ≤ r * F.dist a b := by
    simpa [abs_of_nonneg, hr.1, F.dist_nonneg] using hG.dist_along_le (u := 0) (by simp) hr a b b
  have right : G.dist (along a b r) (of b) ≤ (1 - r) * F.dist a b := by
    simpa [← one_sub_mul, abs_of_nonneg, hr.2, F.dist_nonneg] using
      hG.dist_along_le (w := 1) hr (by simp) a b b
  have triangle := G.dist_triangle (of a) (along a b r) (of b)
  constructor <;> rw [hG.dist_of] at * <;> linarith
end Tensor.Functional.IsMeanExtension
end
end
end

-- New.Model.Geodesic.Convexity
section
open Finset Filter Real
open Fintype (card)
namespace Tensor.Functional
open TensorClass Partitions RandomPoint
variable {K : Type} [ValuedSeminormedRing K] {P : Type} {r : ℝ} {F : Functional K P}
    {p c c' q : P}
section Crossing
variable {A W : Type} [Fintype A] [Fintype W]
variable (K) in
noncomputable abbrev fourLegs (M : Matrix (A × W) (A × W) ℤ) : TensorClass K (Fin 4) :=
  classOf (((single A 0).prod (single W 1)).prod ((single A 2).prod (single W 3)))
    fun z => M z.1 z.2
variable (F)
theorem wire_add_wire_le_fourLegs_one [DecidableEq A] [DecidableEq W] :
    wire K 0 2 A + wire K 1 3 W ≤ fourLegs K (1 : Matrix (A × W) _ ℤ) := by
  have diagonal (a a' : A × W) (ne : ((1 : Matrix _ _ ℤ) a a' : K) ≠ 0) : a = a' := by
    by_contra off
    simp [Matrix.one_apply_ne off] at ne
  simp only [wire, ghz]
  refine IsSimulatedBy.of_injective (h := fun a => (a, a)) (fun _ _ => congrArg Prod.fst)
    ?weights (fun z ne _ => ⟨z.1, Prod.ext rfl (diagonal _ _ ne)⟩) ?legs
  case weights => simp
  case legs => simp +contextual
theorem comap_fourLegs_partialTranspose (M : Matrix (A × W) (A × W) ℤ) (p q m c : P) :
    F.comap ![p, m, q, c] (fourLegs K M) =
      F.comap ![q, m, p, c] (fourLegs K M.partialTranspose) := by
  let swap : Function.End ((A × W) × A × W) := fun ((a, w), a', w') => ((a', w), a, w')
  have involutive : Function.Involutive swap := fun _ => rfl
  refine congrArg F (classOf_congr involutive.toPerm (fun _ => rfl) ?_)
  simp [swap, Fin.forall_fin_succ, and_left_comm]
theorem comap_fourLegs_le (M : Matrix (A × W) (A × W) ℤ) :
    F.comap ![p, p, c, c] (fourLegs K M) ≤ exp (F.dist p c * log M.rank) := by
  obtain ⟨u, w, factor⟩ := M.exists_mul_eq_of_rank_le le_rfl
  have eq : (fun z => (M z.1 z.2 : K)) = ∑ b, (Tensor.kron (u · b : _ → K) (w b ·)) :=
    funext fun z => by simpa [Matrix.mul_apply] using congr(($factor.symm z.1 z.2 : K))
  let G := F.comap ![p, c]
  let κ : Partitions (Fin 2) _ := (single (A × W) 0).prod (single (A × W) 1)
  have vector (v) (μ : A × W → ℤ) : G (classOf (single _ v) (μ ·)) ≤ 1 :=
    G.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp) v)
  have rank_one (b) : G (classOf κ ((Tensor.kron (u · b) (w b ·)))) ≤ 1 := by
    grw [classOf_prod, apply_add, vector, one_mul, vector]
    exact G.nonneg _
  calc _ = G (classOf κ fun z => M z.1 z.2) := by
        refine congrArg F (classOf_congr (.refl _) (by simp) ?_)
        simp [κ, Prod.ext_iff, imp_and, and_assoc, Fin.forall_fin_succ]
    _ ≤ 1 * exp (F.dist p c * log (card (Fin M.rank))) := by
        rw [eq]
        exact F.apply_sum_le ![p, c] univ zero_le_one fun b _ => rank_one b
    _ = _ := by simp
end Crossing
theorem IsMeanExtension.dist_along_mul_log_two_le {G} (hG : F.IsMeanExtension G)
    (hr : r ∈ Set.Icc 0 1) {d β : ℝ} (left : F.dist p c ≤ r * d) (right : F.dist c q ≤ (1 - r) * d)
    (hβ : β ∈ Set.Ioc 0 1) :
    G.dist (of c) (along p q r) * log 2 ≤ 24 / β * (d - F.dist p q) + β * d := by
  set δ := G.dist (of c) (along p q r)
  have detour : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q]
  have nonneg : 0 ≤ d := by linarith [F.dist_nonneg p q]
  obtain ⟨hr₀, hr₁, hβ₀⟩ : 0 ≤ r ∧ 0 ≤ 1 - r ∧ 0 < β := by simp [hr.1, hr.2, hβ.1]
  let y (v) := along (![p, p, c, c] v) (![c, q, q, c] v) r
  let ℓ := G.dist (y 0) (y 2)
  have long := calc F.dist p q
    _ ≤ G.dist (of p) (y 0) + ℓ + G.dist (y 2) (of q) := by
        grw [← G.dist_triangle, ← G.dist_triangle, hG.dist_of]
    _ = r * F.dist p c + ℓ + (1 - r) * F.dist c q := by
        simp [y, (hG.isBetween_along hr ..).left, (hG.isBetween_along hr ..).right, hG.dist_of]
    _ ≤ r * (r * d) + ℓ + (1 - r) * ((1 - r) * d) := by gcongr
  have deficit : 2 * (r * (1 - r)) * d - ℓ ≤ d - F.dist p q := by linear_combination long
  refine le_of_frequently_nat_mul_le_add_log (c := 0) (d := G.ghzRate y * 4)
    ((Fermion.eventually_exists_crossingDecomposition hβ).frequently.mono ?_)
  intro n ⟨A, _, _, _, T, heavy, sum_eq, thin⟩
  set α := log (card A)
  replace heavy : α ≤ n * (24 / β) := heavy
  replace thin (i) : log (T i).rank + log (T i).partialTranspose.rank ≤ 2 * α + β * n := thin i
  have term (i) : G.comap y (fourLegs K (T i)) ≤ exp (r * (1 - r) * d * (2 * α + β * n)) := by
    have first : F.comap ![p, p, c, c] (fourLegs K (T i)) ≤ exp (r * d * log (T i).rank) := by
      grw [← left, comap_fourLegs_le]
    have last : F.comap ![c, q, q, c] (fourLegs K (T i)) ≤
        exp ((1 - r) * d * log (T i).partialTranspose.rank) := by
      grw [← right, comap_fourLegs_partialTranspose, comap_fourLegs_le, F.dist_comm]
    refine (hG.comap_along_le hr first last).trans (exp_le_exp.2 ?_)
    linear_combination r * (1 - r) * d * thin i
  have total : ℓ * α + δ * (n * log 2) ≤
      r * (1 - r) * d * (2 * α + β * n) + G.ghzRate y * 4 * log (n + 1) := exp_le_exp.1 <| calc
    _ = G.comap y (wire K 0 2 A + wire K 1 3 (Fin n → Fin 2)) := by
        simp [y, ℓ, δ, α, G.dist_comm (of c), exp_add]
    _ ≤ G.comap y (fourLegs K (∑ i, T i)) := by
        rw [sum_eq]
        exact (G.comap y).isAsympMonotone.monotone wire_add_wire_le_fourLegs_one
    _ ≤ exp _ * exp (G.ghzRate y * log (card (Fin _))) := by
        simpa only [fourLegs, sum_fn, Matrix.sum_apply, Int.cast_sum] using!
          G.apply_sum_le y univ (exp_nonneg _) fun i _ => term i
    _ = _ := by simp [← exp_add, mul_assoc]
  set error := G.ghzRate y * 4 * log (n + 1)
  calc n * (δ * log 2)
    _ ≤ (2 * (r * (1 - r)) * d - ℓ) * α + r * (1 - r) * (β * d * n) + error := by
        linear_combination total
    _ ≤ (d - F.dist p q) * (n * (24 / β)) + 1 * (β * d * n) + error := by
        gcongr
        bound
    _ = _ := by ring
theorem uniform_convexity (hr : r ∈ Set.Icc 0 1) {d : ℝ}
    (hc : F.dist p c ≤ r * d ∧ F.dist c q ≤ (1 - r) * d)
    (hc' : F.dist p c' ≤ r * d ∧ F.dist c' q ≤ (1 - r) * d) :
    F.dist c c' ^ 2 ≤ 32 ^ 2 * d * (d - F.dist p q) := by
  set δ := F.dist c c'
  have detour : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q]
  have near : δ ≤ d := by
    linarith [F.dist_triangle c p c', F.dist_triangle c q c', F.dist_comm c p, F.dist_comm q c']
  obtain zero | pos : δ = 0 ∨ 0 < δ := (F.dist_nonneg ..).eq_or_lt'
  · simpa [zero] using mul_nonneg (by linarith : 0 ≤ 32 ^ 2 * d) detour
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m := along p q r
  have hd : 0 < d := by linarith
  let β := δ / (4 * d)
  have hβ : β ∈ Set.Ioc 0 1 := ⟨by positivity, by bound⟩
  have bound := calc δ * log 2
    _ ≤ (G.dist (of c) m + G.dist (of c') m) * log 2 := by
        grw [G.dist_comm (of c'), ← G.dist_triangle, hG.dist_of]
    _ ≤ 2 * (24 / β * (d - F.dist p q) + β * d) := by
        linarith [hG.dist_along_mul_log_two_le hr hc.1 hc.2 hβ,
          hG.dist_along_mul_log_two_le hr hc'.1 hc'.2 hβ]
    _ = 192 * d * (d - F.dist p q) / δ + δ / 2 := by
        simp only [β]
        field
  rw [← sub_le_iff_le_add, le_div_iff₀ pos] at bound
  nlinarith [log_two_gt_d9, sq_nonneg δ]
variable (F)
theorem comap_le_of_isBetween {V : Type} (x : TensorClass K V) {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.comap e x ≤ F.comap a x ^ (1 - r) * F.comap c x ^ r := by
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m (v) := along (a v) (c v) r
  have same (v) : G.dist (m v) (of (e v)) = 0 := by
    obtain ⟨left, right⟩ := hG.isBetween_along hr (a v) (c v)
    simpa using uniform_convexity hr ⟨left.le, right.le⟩
      (by simp [hG.dist_of, (h v).left, (h v).right])
  obtain ⟨Q, b, moved⟩ : ∃ Q : Finset V, ∃ b, ∀ y y',
      G.comap y' x ≤ G.comap y x * exp (∑ v : Q, b * G.dist (y v) (y' v)) :=
    (exists_le_mul_exp_sum_dist _ x).imp fun _ => .imp fun _ h => h.2 G
  have constant (y) : F.comap y x = G.comap (of ∘ y) x := by rw [← hG.comap_eq, comap_comap]
  obtain zero | value : F.comap e x = 0 ∨ 0 < F.comap e x := (nonneg ..).eq_or_lt'
  · exact zero.trans_le (by bound)
  have pos (y) : 0 < F.comap y x := by
    rw [constant] at value ⊢
    exact pos_of_mul_pos_left (value.trans_le (moved ..)) (exp_nonneg _)
  calc F.comap e x ≤ G.comap m x := by simpa [constant, same] using moved m (of ∘ e)
    _ ≤ exp ((1 - r) * log (F.comap a x) + r * log (F.comap c x)) :=
        hG.comap_along_le hr (le_exp_log _) (le_exp_log _)
    _ = _ := by simp [rpow_def_of_pos, pos, exp_add, mul_comm]
theorem ghzRate_le_of_isBetween {V : Type} [Fintype V] [Nonempty V] {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.ghzRate e ≤ (1 - r) * F.ghzRate a + r * F.ghzRate c := by
  simpa [comap_ghz, ← exp_mul, ← exp_add, mul_right_comm _ (log 2), ← add_mul, log_pos, mul_comm r,
    mul_comm (1 - r)] using F.comap_le_of_isBetween (ghz Bool) hr h
theorem dist_le_of_isBetween {p c q p' c' q' : P} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : F.IsBetween r p c q) (h' : F.IsBetween r p' c' q') :
    F.dist c c' ≤ (1 - r) * F.dist p p' + r * F.dist q q' :=
  F.ghzRate_le_of_isBetween hr (Fin.forall_fin_two.2 ⟨h, h'⟩)
end Tensor.Functional
end

-- New.Model.Geodesic.Compactness
section
open Topology
namespace Tensor.Functional
variable {K : Type} [ValuedSeminormedRing K] {P : Type}
noncomputable instance : TopologicalSpace (Functional K P) :=
  .induced (⇑) inferInstance
protected theorem continuous_apply (a : TensorClass K P) :
    Continuous fun F : Functional K P => F a :=
  (continuous_apply a).comp continuous_induced_dom
theorem continuous_dist (p q : P) : Continuous fun F : Functional K P => F.dist p q :=
  ((Functional.continuous_apply _).log fun F => by simp [comap_ghz]).div_const _
theorem isClosedEmbedding_coe : IsClosedEmbedding ((⇑) : Functional K P → TensorClass K P → ℝ) := by
  refine ⟨DFunLike.coe_injective.isEmbedding_induced, ?_⟩
  convert isClosed_setOf_isAsympMonotone.inter
    (MonoidHom.isClosed_range_coe (Multiplicative (TensorClass K P)) ℝ) using 1
  apply subset_antisymm
  · rintro _ ⟨F, rfl⟩
    exact ⟨F.isAsympMonotone, F.toMonoidHom, rfl⟩
  · rintro _ ⟨obeys, χ, rfl⟩
    exact ⟨⟨AddChar.toMonoidHomEquiv.symm χ, obeys⟩, rfl⟩
theorem exists_apply_le_of_dist_le (a : TensorClass K P) (z : P) (b : P → ℝ) :
    ∃ M, ∀ F : Functional K P, (∀ p, F.dist z p ≤ b p) → F a ≤ M := by
  obtain ⟨x, rel⟩ := a.exists_push_const_rel_scalar_one z
  obtain ⟨Q, c, hc, moved⟩ := exists_le_mul_exp_sum_dist P a
  refine ⟨.exp x * .exp (∑ p : Q, c * b p), fun F near => ?_⟩
  have gathered : F.comap (fun _ => z) a ≤ .exp x := by simpa using F.isAsympMonotone.le_exp rel
  grw [← near, ← gathered]
  simpa using moved F (fun _ => z) id
theorem isCompact_of_dist_le {C : Set (Functional K P)} (hC : IsClosed C) (z : P)
    (h : ∀ p, ∃ b, ∀ F ∈ C, F.dist z p ≤ b) : IsCompact C := by
  choose b hb using h
  choose M bounded using fun a : TensorClass K P => exists_apply_le_of_dist_le a z b
  have box : IsCompact {F : Functional K P | ⇑F ∈ Set.Icc 0 M} :=
    isClosedEmbedding_coe.isCompact_preimage isCompact_Icc
  exact box.of_isClosed_subset hC fun F hF => ⟨F.nonneg, fun a => bounded a F (hb · F hF)⟩
end Tensor.Functional
end

-- New.Model.Geodesic.Basic
section
open Finset Filter Topology
abbrev Plane : Type := ℝ × ℝ
namespace Tensor
variable {K : Type} [ValuedSeminormedRing K] {V : Type}
namespace Functional
variable {f : Functional K Plane} {v : Plane} {σ : ℝ}
variable (f v σ) in
def HasSpeedAlong : Prop := ∀ p (s : ℝ), f.dist p (p + s • v) = |s| * σ
theorem HasSpeedAlong.isBetween (h : f.HasSpeedAlong v σ) (p) (a b : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    f.IsBetween r (p + a • v) (p + ((1 - r) * a + r * b) • v) (p + b • v) := by
  have line (a b : ℝ) : f.dist (p + a • v) (p + b • v) = |b - a| * σ := by
    simpa [add_assoc, ← add_smul] using h (p + a • v) (b - a)
  have first : (1 - r) * a + r * b - a = r * (b - a) := by ring
  have last : b - ((1 - r) * a + r * b) = (1 - r) * (b - a) := by ring
  simp [isBetween_iff, line, first, last, abs_of_nonneg, hr.1, hr.2, mul_assoc]
theorem HasSpeedAlong.comap_add_smul (h : f.HasSpeedAlong v σ) {b : Plane → ℝ}
    (bounded : ∀ p w, f.dist p (p + w) ≤ b w) (s : ℝ) : f.comap (· + s • v) = f :=
  DFunLike.ext _ _ fun a => by
    have convex : ConvexOn ℝ .univ fun s : ℝ => f.comap (· + s • v) a := by
      refine ⟨convex_univ, fun x _ y _ r' r hr' hr sum => ?_⟩
      obtain rfl : r' = 1 - r := eq_sub_of_add_eq sum
      have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hr'⟩
      exact (f.comap_le_of_isBetween a mem fun p => h.isBetween p x y mem).trans
        (Real.geom_mean_le_arith_mean2_weighted hr' hr (nonneg ..) (nonneg ..) sum)
    obtain ⟨M, le⟩ := exists_apply_le_of_dist_le a 0 b
    have upper (s : ℝ) : f.comap (· + s • v) a ≤ M :=
      le _ fun p => by simpa [add_comm] using bounded (s • v) p
    simpa using convex.eq_of_forall_le upper s 0
end Functional
variable (K) in
structure GeodesicFunctional extends Functional K Plane where
  norm : Seminorm ℝ Plane
  norm_pos : ∀ p ≠ 0, 0 < norm p
  dist_eq_norm_sub (p q) : toFunctional.dist p q = norm (q - p)
namespace GeodesicFunctional
open Functional
noncomputable instance : CoeFun (GeodesicFunctional K) fun _ => TensorClass K Plane → ℝ :=
  ⟨(·.toFunctional)⟩
variable (F : GeodesicFunctional K)
theorem hasSpeedAlong (v : Plane) : F.HasSpeedAlong v (F.norm v) := fun p s => by
  simp [F.dist_eq_norm_sub, map_smul_eq_mul]
theorem isBetween (p q : Plane) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    F.IsBetween r p ((1 - r) • p + r • q) q := by
  convert (F.hasSpeedAlong (q - p)).isBetween p 0 1 hr using 1 <;> module
theorem comap_le_rpow_mul_rpow (a : TensorClass K V) (y y' : V → Plane) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hsr : s + r = 1) :
    F.comap (s • y + r • y') a ≤ F.comap y a ^ s * F.comap y' a ^ r := by
  obtain rfl : s = 1 - r := eq_sub_of_add_eq hsr
  have r_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.mp hs⟩
  exact F.comap_le_of_isBetween a r_mem fun v => F.isBetween _ _ r r_mem
theorem comap_add_const (y : V → Plane) (c : Plane) : F.comap (y · + c) = F.comap y := by
  have slide : F.comap (· + (1 : ℝ) • c) = F.toFunctional :=
    (F.hasSpeedAlong c).comap_add_smul (b := F.norm) (by simp [F.dist_eq_norm_sub]) 1
  simpa using! congrArg (comap · y) slide
theorem exists_mul_norm_le : ∃ c > 0, ∀ p, c * ‖p‖ ≤ F.norm p := by
  obtain ⟨q, hq, least⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn (by simp)
    F.norm.convexOn.locallyLipschitz.continuous.continuousOn
  refine ⟨F.norm q, F.norm_pos q (ne_zero_of_mem_unit_sphere ⟨q, hq⟩), fun p => ?_⟩
  obtain rfl | ne := eq_or_ne p 0
  · simp
  · simpa [map_smul_eq_mul, le_inv_mul_iff₀', ne] using
      least (a := ‖p‖⁻¹ • p) (by simp [norm_smul, ne])
class IsHomogeneous : Prop where
  comap_smul {V : Type} (y : V → Plane) (a : TensorClass K V) {t : ℝ} (ht : 0 < t) :
    F.comap (t • y) a = F.comap y a ^ t
theorem curvature_pos {e u : Plane} {κ : ℝ} (ne : e ≠ 0) (unit : F.norm u = 1)
    (expansion : ∀ x, Tendsto (fun y => y * (F.norm (x • e + y • u) - y)) atTop (𝓝 (κ * x ^ 2))) :
    0 < κ := by
  let k (y : ℝ) := max (y * (F.norm (e + y • u) - y)) (y * (F.norm (y • u - e) - y))
  have limit : Tendsto k atTop (𝓝 κ) := by
    simpa [neg_add_eq_sub] using (expansion 1).max (expansion (-1))
  have close : ∀ᶠ y in atTop, F.dist (-e) e ^ 2 ≤ 64 ^ 2 * (k y + (k y / y) ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    set d := y + k y / y
    have near : F.norm (e + y • u) ≤ d ∧ F.norm (y • u - e) ≤ d := by
      simp [d, k, ← sub_le_iff_le_add', le_div_iff₀' hy]
    have height : F.dist (-(y • u)) (y • u) = 2 * y := by
      simp [F.dist_eq_norm_sub, ← two_smul ℝ, map_smul_eq_mul, abs_of_pos hy, unit]
    calc _ ≤ 32 ^ 2 * (2 * d) * (2 * d - F.dist (-(y • u)) (y • u)) := by
          apply F.uniform_convexity (r := 1 / 2) <;>
            norm_num [F.dist_eq_norm_sub, neg_add_eq_sub, add_comm _ e, near, ← mul_assoc]
      _ = _ := by
          simp only [height, d]
          field
  have apart : 0 < F.dist (-e) e :=
    F.dist_eq_norm_sub .. ▸ F.norm_pos _ (by simpa [← two_smul ℝ])
  have square : Tendsto (fun y => (k y / y) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (limit.div_atTop tendsto_id).pow 2
  linarith [ge_of_tendsto ((limit.add square).const_mul _) close, pow_pos apart 2]
class IsCurved : Prop where
  norm_zero_one : F.norm (0, 1) = 1
  tendsto_mul_norm_sub (x) : Tendsto (fun y => y * (F.norm (x, y) - y)) atTop (𝓝 (x ^ 2))
@[simp] theorem norm_zero_mk [F.IsCurved] (y : ℝ) : F.norm (0, y) = |y| := by
  simpa [IsCurved.norm_zero_one] using map_smul_eq_mul F.norm y (0, 1)
end GeodesicFunctional
end Tensor
end

-- New.Model.Geodesic.NormedPlane.Existence
section
open Filter Topology Set NumberField
namespace Tensor
open RandomPoint
variable {K P : Type} [Field K] [NumberField K]
namespace Functional
variable {f : Functional (𝓞 K) Plane} {L σ : ℝ}
theorem nonempty_geodesicFunctional_of_axis (hσ : 0 < σ)
    (bounds : ∀ p q, f.dist p q ∈ Icc |q.2 - p.2| (L * |q.1 - p.1| + |q.2 - p.2|))
    (axis : ∀ x x', f.dist (x, 0) (x', 0) = |x' - x| * σ) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  have up : f.HasSpeedAlong (0, 1) 1 := fun (x, y) s => by simpa using bounds (x, y) (x, y + s)
  have bounded (p w) : f.dist p (p + w) ≤ L * |w.1| + |w.2| := by simpa using (bounds p (p + w)).2
  have across : f.HasSpeedAlong (1, 0) σ := fun (x, y) s => by
    rw [← up.comap_add_smul bounded (-y)]
    simp [axis]
  have invariant (p : Plane) : f.comap (· + p) = f :=
    calc _ = (f.comap (· + p.2 • (0, 1))).comap (· + p.1 • (1, 0)) := by
          simp [Function.comp_def, add_assoc]
      _ = f := by rw [up.comap_add_smul bounded, across.comap_add_smul bounded]
  obtain ⟨N, eq⟩ : ∃ N : Plane → ℝ, ∀ p q, f.dist p q = N (q - p) :=
    ⟨f.dist 0, fun p q => by simpa using congrArg (dist · 0 (q - p)) (invariant p)⟩
  have zero : N 0 = 0 := by simpa using (eq 0 0).symm
  have add_le (v w) : N (v + w) ≤ N v + N w := by simpa [eq] using f.dist_triangle 0 v (v + w)
  have shrink (w : Plane) {r : ℝ} (hr : r ∈ Icc 0 1) : N (r • w) ≤ r * N w := by
    simpa [eq, zero, Prod.smul_def, Prod.sub_def] using f.dist_le_of_isBetween hr
      (across.isBetween (w.1, 0) 0 (-w.1) hr) (up.isBetween (w.1, 0) 0 w.2 hr)
  have smul_le (t : ℝ) (w) : N (t • w) ≤ |t| * N w := by
    wlog ht : 0 ≤ t generalizing t
    · have symm : N (t • w) = N (-t • w) := by simpa [eq] using f.dist_comm 0 (t • w)
      simpa [symm] using this (-t) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have pos := ht.trans_lt hn
    calc N (t • w) = N (∑ _ : Fin n, (t / n) • w) := by
          simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ pos.ne']
      _ ≤ ∑ _ : Fin n, t / n * N w := by
          grw [Finset.le_sum_of_subadditive N zero.le add_le,
            shrink w (unitInterval.div_mem ht pos.le hn.le)]
      _ = _ := by simp [abs_of_nonneg ht, field]
  refine ⟨f, .ofSMulLE N zero add_le smul_le, fun (x, y) ne => show 0 < N (x, y) from ?_, eq⟩
  obtain rfl | slanted := eq_or_ne y 0
  · calc 0 < |x| * σ := by simpa [hσ] using ne
      _ = N (x, 0) := by simpa [eq] using (axis 0 x).symm
  · calc 0 < |y| := abs_pos.2 slanted
      _ ≤ N (x, y) := by simpa [eq] using (bounds 0 (x, y)).1
variable {η η' r : ℝ}
variable (K L η) in
def ruledStrips : Set (Functional (𝓞 K) Plane) :=
  {f | ∀ p q, f.dist p q ≤ L * |q.1 - p.1| + |q.2 - p.2|} ∩
    {f | ∀ p q, |p.2| ≤ η → |q.2| ≤ η → |q.2 - p.2| ≤ f.dist p q}
theorem isClosed_ruledStrips : IsClosed (ruledStrips K L η) := by
  simp only [ruledStrips, Set.ofPred_forall]
  apply IsClosed.inter <;> repeat refine isClosed_iInter fun _ => ?_
  all_goals apply isClosed_le <;> first | exact continuous_dist _ _ | exact continuous_const
variable (f) in
noncomputable abbrev magnify (c : Plane) (hr : 0 < r) : Functional (𝓞 K) Plane :=
  (f.comap (r • · + c)).scale (inv_pos.2 hr)
theorem magnify_mem_ruledStrips (hf : f ∈ ruledStrips K L η) (u) (hr : 0 < r) (le : r * η' ≤ η) :
    f.magnify (u, 0) hr ∈ ruledStrips K L η' := by
  let A (p : Plane) := r • p + (u, 0)
  have inside {p : Plane} (hp : |p.2| ≤ η') : |(A p).2| ≤ η := by
    grw [← le, ← hp]
    simp [A, abs_of_pos hr]
  refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
  · simpa [A, inv_mul_le_iff₀ hr, ← mul_sub, abs_of_pos hr, mul_add, mul_left_comm]
      using hf.1 (A p) (A q)
  · simpa [A, le_inv_mul_iff₀ hr, ← mul_sub, abs_of_pos hr]
      using hf.2 (A p) (A q) (inside hp) (inside hq)
theorem nonempty_geodesicFunctional_of_strip (hf : f ∈ ruledStrips K L η) (hη : 0 < η)
    (apart : 0 < f.dist (0, 0) (1, 0)) : Nonempty (GeodesicFunctional (𝓞 K)) := by
  have compact : IsCompact (ruledStrips K L η) :=
    isCompact_of_dist_le isClosed_ruledStrips 0 fun p => ⟨_, fun g hg => hg.1 0 p⟩
  obtain ⟨g, hg, widest⟩ :=
    compact.exists_isMaxOn ⟨f, hf⟩ (continuous_dist (0, 0) (1, 0)).continuousOn
  set σ := g.dist (0, 0) (1, 0)
  have hσ : 0 < σ := apart.trans_le (widest hf)
  have part {u w} (hu : 0 ≤ u) (le : u ≤ w) (hw : w ≤ 1) : g.dist (u, 0) (w, 0) ≤ (w - u) * σ := by
    obtain rfl | lt := le.eq_or_lt
    · simp
    have mem : g.magnify (u, 0) (sub_pos.2 lt) ∈ ruledStrips K L η :=
      magnify_mem_ruledStrips hg _ _ (mul_le_of_le_one_left hη.le (by linarith))
    simpa [inv_mul_le_iff₀, lt] using widest mem
  have segment {u w} (hu : u ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
      g.dist (u, 0) (w, 0) = |w - u| * σ := by
    wlog le : u ≤ w generalizing u w
    · rw [g.dist_comm, abs_sub_comm, this hw hu (le_of_not_ge le)]
    rw [abs_of_nonneg (sub_nonneg.2 le)]
    linarith [part le_rfl hu.1 hu.2, part hu.1 le hw.2, part hw.1 hw.2 le_rfl,
      g.dist_triangle (0, 0) (u, 0) (1, 0), g.dist_triangle (u, 0) (w, 0) (1, 0)]
  let Z (s : ℝ) := g.magnify (2⁻¹, 0) (Real.exp_pos s)
  have small (x) : Tendsto (Real.exp · * x) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const x
  have wide (η') : ∀ᶠ s in atBot, Z s ∈ ruledStrips K L η' :=
    ((small η').eventually_le_const hη).mono fun s => magnify_mem_ruledStrips hg _ _
  obtain ⟨h, -, limit⟩ := compact.exists_mapClusterPt (le_principal_iff.2 (wide η))
  have bounds (p q : Plane) : h.dist p q ∈ Icc |q.2 - p.2| (L * |q.1 - p.1| + |q.2 - p.2|) :=
    have ⟨upper, lower⟩ := isClosed_ruledStrips.mem_of_mapClusterPt limit (wide (max |p.2| |q.2|))
    ⟨lower p q (le_max_left ..) (le_max_right ..), upper p q⟩
  have axis (x x') : h.dist (x, 0) (x', 0) = |x' - x| * σ := by
    have inside (x) : ∀ᶠ s in atBot, Real.exp s * x + 2⁻¹ ∈ Icc 0 1 :=
      ((small x).add_const _).eventually_mem (Icc_mem_nhds (by norm_num) (by norm_num))
    refine (isClosed_eq (continuous_dist ..) continuous_const).mem_of_mapClusterPt limit ?_
    filter_upwards [inside x, inside x'] with s hx hx'
    simp [Z, segment hx hx', ← mul_sub, σ, mul_assoc]
  exact nonempty_geodesicFunctional_of_axis hσ bounds axis
variable {G : Functional (𝓞 K) P}
theorem abs_dist_sub_dist_le (G : Functional (𝓞 K) P) (q p p' : P) :
    |G.dist q p' - G.dist q p| ≤ G.dist p p' := by
  grind [G.dist_triangle q p p', G.dist_triangle q p' p, G.dist_comm p p']
theorem IsBetween.gromovProduct_le {a c b : P} (h : G.IsBetween r a c b) (q : P) :
    G.gromovProduct q a b ≤ G.dist q c := by
  rw [gromovProduct]
  linarith [G.dist_triangle q c a, G.dist_triangle q c b, G.dist_comm c a, h.left, h.right]
theorem exists_polarCoordinates (G : Functional (𝓞 K) P) (q : P) : ∃ E : Functional (𝓞 K) (P × ℝ),
    (∀ p p' y z, E.dist (p, y) (p', z) ≤ 3 * G.dist p p' + |z - y|) ∧
    ∀ ⦃p p' y z⦄, y ∈ Icc 0 (G.dist q p) → z ∈ Icc 0 (G.dist q p') →
      max |z - y| (y + z - 2 * G.gromovProduct q p p') ≤ E.dist (p, y) (p', z) := by
  obtain ⟨E, hE⟩ := G.exists_isMeanExtension
  have fraction (p y) : ∃ r ∈ Icc 0 1, r * G.dist q p = max 0 (min y (G.dist q p)) :=
    intermediate_value_Icc zero_le_one (f := (· * G.dist q p)) (by fun_prop)
      (by simp [G.dist_nonneg])
  choose r hr radius using fraction
  let R (p y) := along q p (r p y)
  refine ⟨E.comap fun x => R x.1 x.2, fun p p' y z => ?upper, fun p p' y z hy hz => ?lower⟩
  case upper =>
    grw [dist_comap, hE.dist_along_le (hr ..) (hr ..), radius, radius]
    grind [G.abs_dist_sub_dist_le q p p']
  case lower =>
    have ray {p y} (hy : y ∈ Icc 0 (G.dist q p)) :
        E.dist (of q) (R p y) = y ∧ E.dist (R p y) (of p) = G.dist q p - y := by
      simpa [isBetween_iff, hE.dist_of, sub_mul, radius, hy.1, hy.2] using
        hE.isBetween_along (hr p y) q p
    have radii : |z - y| ≤ E.dist (R p y) (R p' z) := by
      simpa [ray hy, ray hz] using E.abs_dist_sub_dist_le (of q) (R p y) (R p' z)
    have detour : G.dist p p' ≤ G.dist q p - y + E.dist (R p y) (R p' z) + (G.dist q p' - z) := by
      grw [← (ray hy).2, ← (ray hz).2, E.dist_comm _ (of p), ← E.dist_triangle, ← E.dist_triangle,
        hE.dist_of]
    rw [dist_comap, gromovProduct]
    exact max_le radii (by linarith)
theorem nonempty_geodesicFunctional_of_gromovProduct_lt {F : Functional (𝓞 K) P} {q a a' b : P}
    (gap : F.gromovProduct q a a' < min (F.gromovProduct q a b) (F.gromovProduct q a' b)) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  obtain ⟨E, upper, lower⟩ := G.exists_polarCoordinates (of q)
  obtain ⟨ρ, above, below⟩ := exists_between gap
  rw [lt_min_iff] at below
  have pos : 0 < ρ := (F.gromovProduct_nonneg ..).trans_lt above
  obtain ⟨c, lt, apart⟩ : ∃ c, ρ < F.gromovProduct q c b ∧ 0 < E.dist (of c, ρ) (of b, ρ) := by
    have reach {x} (lt : ρ < F.gromovProduct q x b) : ρ ∈ Icc 0 (G.dist (of q) (of x)) := by
      grind [gromovProduct, hG.dist_of, F.dist_triangle q x b]
    have parted : ρ + ρ - 2 * F.gromovProduct q a a' ≤ E.dist (of a, ρ) (of a', ρ) := by
      simpa [gromovProduct, hG.dist_of] using
        le_of_max_le_right (lower (reach below.1) (reach below.2))
    by_contra! together
    linarith [together a below.1, together a' below.2,
      E.dist_triangle (of a, ρ) (of b, ρ) (of a', ρ), E.dist_comm (of a', ρ) (of b, ρ)]
  let γ (u : ℝ) := along c b (projIcc 0 1 zero_le_one u)
  have lipschitz (u v) : G.dist (γ u) (γ v) ≤ F.dist c b * |v - u| := by
    grw [hG.dist_along_le (Subtype.prop _) (Subtype.prop _), ← sub_mul, abs_mul,
      abs_projIcc_sub_projIcc]
    simp [mul_comm, abs_of_nonneg (F.dist_nonneg c b)]
  have long (u) : F.gromovProduct q c b ≤ G.dist (of q) (γ u) := by
    simpa [gromovProduct, hG.dist_of] using
      (hG.isBetween_along (Subtype.prop _) c b).gromovProduct_le (of q)
  let η := min ρ (F.gromovProduct q c b - ρ)
  have inside {p : Plane} (hp : |p.2| ≤ η) : ρ + p.2 ∈ Icc 0 (G.dist (of q) (γ p.1)) := by
    grind [long p.1]
  let f := E.comap fun p : Plane => (γ p.1, ρ + p.2)
  have strip : f ∈ ruledStrips K (3 * F.dist c b) η := by
    refine ⟨fun p p' => ?_, fun p p' hp hp' => ?_⟩
    · grw [dist_comap, upper, lipschitz, add_sub_add_left_eq_sub, mul_assoc]
    · simpa [f] using le_of_max_le_left (lower (inside hp) (inside hp'))
  exact nonempty_geodesicFunctional_of_strip strip (lt_min pos (sub_pos.2 lt))
    (by simpa [f, γ] using apart)
end Functional
theorem HasNonTreeFunctional.nonempty_geodesicFunctional (h : HasNonTreeFunctional K) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  obtain ⟨F, not_tree⟩ := h
  have gap : F.gromovProduct 3 0 2 < min (F.gromovProduct 3 0 1) (F.gromovProduct 3 2 1) := by
    grind [F.dist_comm, Functional.gromovProduct]
  exact F.nonempty_geodesicFunctional_of_gromovProduct_lt gap
end Tensor
end

-- New.Model.Gaussian.Layout.GHZRate
section
open Real TopologicalSpace NonemptyCompacts Metric
namespace Tensor.GeodesicFunctional
variable {K : Type} [ValuedSeminormedRing K] {ι : Type} [Fintype ι] [Nonempty ι]
  (F : GeodesicFunctional K) {S T : NonemptyCompacts Plane} {y : ι → Plane}
theorem convexOn_ghzRate : ConvexOn ℝ Set.univ fun y : ι → Plane => F.ghzRate y := by
  refine ⟨convex_univ, fun y _ y' _ s r hs hr sum => ?_⟩
  obtain rfl : s = 1 - r := eq_sub_of_add_eq sum
  have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hs⟩
  exact F.ghzRate_le_of_isBetween mem fun v => F.isBetween _ _ r mem
theorem exists_ghzRate_le {C : Set Plane} (h : ∀ v, y v ∈ convexHull ℝ C) :
    ∃ z : ι → Plane, (∀ v, z v ∈ C) ∧ F.ghzRate y ≤ F.ghzRate z := by
  simpa using F.convexOn_ghzRate.exists_ge_of_mem_convexHull (t := Set.univ.pi fun _ => C) (by simp)
    (by simpa [convexHull_pi] using h)
noncomputable def ghzRateOn (S : NonemptyCompacts Plane) : ℝ :=
  ⨆ y : Σ n, Fin (n + 1) → S, F.ghzRate fun i => (y.2 i : Plane)
theorem ghzRateOn_nonneg (S) : 0 ≤ F.ghzRateOn S :=
  Real.iSup_nonneg fun _ => F.ghzRate_nonneg _
theorem ghzRate_le_ghzRateOn (h : ∀ v, y v ∈ S) : F.ghzRate y ≤ F.ghzRateOn S := by
  obtain ⟨C, around, -⟩ := (convex_convexHull ℝ _)
    |>.exists_subset_interior_convexHull_finset_of_isCompact S.isCompact.convexHull Filter.univ_mem
  have polygon : ↑S ⊆ convexHull ℝ (C : Set Plane) :=
    (subset_convexHull ..).trans (around.trans interior_subset)
  have bound (z : Σ n, Fin (n + 1) → S) :
      F.ghzRate (z.2 · : _ → Plane) ≤ F.ghzRate fun c : C => c :=
    have ⟨_, corners, le⟩ := F.exists_ghzRate_le fun i => polygon (z.2 i).2
    le.trans (F.ghzRate_mono (by simpa [Set.range_subset_iff] using corners))
  let e := Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := ι))).symm
  refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 bound⟩ ⟨_, fun i => ⟨_, h (e.symm i)⟩⟩ ?_
  exact F.ghzRate_mono (e.symm.surjective.range_comp y).ge
theorem ghzRateOn_le_of_subset_convexHull (h : ↑S ⊆ convexHull ℝ (T : Set Plane)) :
    F.ghzRateOn S ≤ F.ghzRateOn T :=
  ciSup_le fun z =>
    have ⟨_, mem, le⟩ := F.exists_ghzRate_le fun i => h (z.2 i).2
    le.trans (F.ghzRate_le_ghzRateOn mem)
theorem ghzRateOn_mono (h : S ≤ T) : F.ghzRateOn S ≤ F.ghzRateOn T :=
  F.ghzRateOn_le_of_subset_convexHull (.trans h (subset_convexHull ..))
theorem ghzRateOn_pair (p q : Plane) : F.ghzRateOn {p, q} = F.dist p q := by
  refine le_antisymm (ciSup_le fun z => F.ghzRate_mono ?_) (F.ghzRate_le_ghzRateOn (by simp))
  rw [Matrix.range_cons_cons_empty]
  exact Set.range_subset_iff.2 fun i => (z.2 i).2
@[simp] theorem ghzRateOn_singleton (p : Plane) : F.ghzRateOn {p} = 0 := by
  simpa [insert] using F.ghzRateOn_pair p p
@[simp] theorem ghzRateOn_zero : F.ghzRateOn 0 = 0 := F.ghzRateOn_singleton 0
theorem exists_forall_diam_le (l : ℝ) :
    ∃ d, ∀ S, F.ghzRateOn S ≤ l → diam (S : Set Plane) ≤ d := by
  obtain ⟨c, pos, normed⟩ := F.exists_mul_norm_le
  refine ⟨l / c, fun S rate =>
    diam_le_of_forall_dist_le_of_nonempty S.nonempty fun p hp q hq => (le_div_iff₀' pos).2 ?_⟩
  calc c * dist p q ≤ F.ghzRateOn {p, q} := by
        grw [dist_eq_norm', normed, F.ghzRateOn_pair, F.dist_eq_norm_sub]
    _ ≤ F.ghzRateOn S := F.ghzRateOn_mono (Set.pair_subset hp hq)
    _ ≤ l := rate
theorem convexOn_ghzRateOn : ConvexOn ℝ .univ F.ghzRateOn := by
  refine ⟨convex_univ, fun S _ T _ a b ha hb sum => ciSup_le fun x => ?_⟩
  choose y hy z hz eq using fun i => mem_smul_add_smul.1 (x.2 i).2
  grw [← funext eq, ← F.ghzRate_le_ghzRateOn hy, ← F.ghzRate_le_ghzRateOn hz]
  exact F.convexOn_ghzRate.2 trivial trivial ha hb sum
theorem continuous_ghzRateOn : Continuous F.ghzRateOn :=
  continuous_of_convexOn F.ghzRateOn_nonneg (fun _ _ => F.ghzRateOn_mono) F.convexOn_ghzRateOn
variable [F.IsHomogeneous] (S T)
theorem ghzRate_smul (y : ι → Plane) {t : ℝ} (ht : 0 < t) :
    F.ghzRate (t • y) = t * F.ghzRate y := by
  rw [Functional.ghzRate, IsHomogeneous.comap_smul y _ ht,
    logb_rpow_eq_mul_logb_of_pos (by simp [F.comap_ghz, exp_pos])]
  rfl
theorem ghzRateOn_smul {t : ℝ} (ht : 0 ≤ t) : F.ghzRateOn (t • S) = t * F.ghzRateOn S := by
  have ge (S) {t : ℝ} (pos : 0 < t) : t * F.ghzRateOn S ≤ F.ghzRateOn (t • S) := by
    rw [ghzRateOn, mul_iSup_of_nonneg pos.le]
    exact ciSup_le fun y => (F.ghzRate_smul _ pos).ge.trans <|
      F.ghzRate_le_ghzRateOn fun i => Set.smul_mem_smul_set (y.2 i).2
  obtain rfl | pos := ht.eq_or_lt
  · simp
  refine le_antisymm ?_ (ge S pos)
  simpa [pos.ne', inv_mul_le_iff₀ pos] using ge (t • S) (inv_pos.2 pos)
theorem ghzRateOn_add_le : F.ghzRateOn (S + T) ≤ F.ghzRateOn S + F.ghzRateOn T := by
  have mean : F.ghzRateOn ((2⁻¹ : ℝ) • (2 : ℝ) • S + (2⁻¹ : ℝ) • (2 : ℝ) • T) ≤ _ :=
    F.convexOn_ghzRateOn.2 trivial trivial (by simp) (by simp) (by norm_num)
  simpa [F.ghzRateOn_smul, smul_smul] using mean
@[simp] theorem ghzRateOn_singleton_add (c : Plane) : F.ghzRateOn ({c} + S) = F.ghzRateOn S := by
  have le (S c) : F.ghzRateOn ({c} + S) ≤ F.ghzRateOn S := by simpa using F.ghzRateOn_add_le {c} S
  have back : S ≤ {-c} + ({c} + S) := fun p hp => by simpa
  exact (le S c).antisymm ((F.ghzRateOn_mono back).trans (le ..))
end Tensor.GeodesicFunctional
end

-- New.Model.Gaussian.Layout.Basic
section
open Finset Tensor Partitions Filter Topology TopologicalSpace Real
open Fintype (card)
noncomputable section
namespace Gaussian
structure Layout (Ω : Type) : Type where
  support : NonemptyCompacts Plane
  partitionAt : Partitions Plane Ω
  partitionAt_of_notMem {p : Plane} (hp : p ∉ support) (s t : Ω) : partitionAt p s t
namespace Layout
variable {Ω Θ W : Type} (L : Layout Ω) (S : NonemptyCompacts Plane)
def on (Y : Plane → Setoid Ω) : Layout Ω where
  support := S
  partitionAt p :=
    ⟨fun s t => p ∈ S → Y p s t, fun _ _ => (Y p).refl' _, fun h hp => (Y p).symm' (h hp),
    fun h h' hp => (Y p).trans' (h hp) (h' hp)⟩
  partitionAt_of_notMem hp _ _ := (absurd · hp)
@[simp] theorem on_support (Y : Plane → Setoid Ω) : (on S Y).support = S := rfl
@[simp] theorem on_partitionAt_r (Y : Plane → Setoid Ω) (p : Plane) (s t : Ω) :
    (on S Y).partitionAt p s t ↔ (p ∈ S → Y p s t) := Iff.rfl
abbrev discreteOn (Ω : Type) : Layout Ω := on S fun _ => ⊥
def commonRefinement (L L' : Layout Ω) : Layout Ω where
  support := L.support ⊔ L'.support
  partitionAt := L.partitionAt ⊓ L'.partitionAt
  partitionAt_of_notMem hp s t :=
    ⟨L.partitionAt_of_notMem (hp <| .inl ·) s t, L'.partitionAt_of_notMem (hp <| .inr ·) s t⟩
@[simp] theorem commonRefinement_support (L L' : Layout Ω) :
    (L.commonRefinement L').support = L.support ⊔ L'.support := rfl
def comap (f : Θ → Ω) : Layout Θ :=
  { L with
    partitionAt p := (L.partitionAt p).comap f
    partitionAt_of_notMem hp _ _ := L.partitionAt_of_notMem hp _ _ }
@[simp] theorem comap_support (f : Θ → Ω) : (L.comap f).support = L.support := rfl
abbrev refineByFibres (c : Ω → Θ) (S : NonemptyCompacts Plane) : Layout Ω :=
  L.commonRefinement ((discreteOn S Θ).comap c)
abbrev prod (L' : Layout Θ) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (L'.comap Prod.snd)
def pow (n : ℕ) : Layout (Fin n → Ω) :=
  { L with
    partitionAt := .pi fun _ => L.partitionAt
    partitionAt_of_notMem hp _ _ _ := L.partitionAt_of_notMem hp _ _ }
@[simp] theorem pow_support (n : ℕ) : (L.pow n).support = L.support := rfl
section Knowledge
variable {L} {p : Plane}
@[simp] theorem partitionAt_commonRefinement {L' : Layout Ω} {s t} :
    (L.commonRefinement L').partitionAt p s t ↔ L.partitionAt p s t ∧ L'.partitionAt p s t := .rfl
@[simp] theorem partitionAt_comap {f : Θ → Ω} {s t} :
    (L.comap f).partitionAt p s t ↔ L.partitionAt p (f s) (f t) := .rfl
@[simp] theorem partitionAt_pow {n s t} :
    (L.pow n).partitionAt p s t ↔ ∀ l, L.partitionAt p (s l) (t l) := .rfl
theorem refineByFibres_le_ker {c : Ω → Θ} {S} (hp : p ∈ S) :
    (L.refineByFibres c S).partitionAt p ≤ .ker c :=
  fun _ _ known => known.2 hp
theorem partitionAt_of_mem_imp {s t} (h : p ∈ L.support → L.partitionAt p s t) :
    L.partitionAt p s t :=
  (em _).elim h (L.partitionAt_of_notMem · s t)
end Knowledge
variable {K : Type} [ValuedSeminormedRing K] [Fintype Ω] [Fintype Θ]
abbrev tensorOn (μ : Ω → K) (P : Finset Plane) : TensorClass K Plane :=
  classOf (L.partitionAt.restrict P) μ
def size (F : GeodesicFunctional K) (μ : Ω → K) : ℝ := ⨆ P, F (L.tensorOn μ P)
variable {L S} {L' L'' : Layout Ω} {X : Layout Θ} (F : GeodesicFunctional K) {μ : Ω → K} {ν : Θ → K}
  {P : Finset Plane} {b : ℝ}
theorem size_nonneg (L : Layout Ω) (μ : Ω → K) : 0 ≤ L.size F μ :=
  iSup_nonneg fun _ => F.nonneg _
theorem apply_tensorOn_mono {Q : Finset Plane} (h : ∀ p ∈ P, p ∈ L.support → p ∈ Q) :
    F (L.tensorOn μ P) ≤ F (L.tensorOn μ Q) :=
  F.isAsympMonotone.monotone <| IsSimulatedBy.of_le fun p _ _ known => restrict_apply.2 fun hp =>
    partitionAt_of_mem_imp fun mem => restrict_apply.1 known (h p hp mem)
theorem apply_tensorOn_sum_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ∀ Q, F (L.tensorOn (μ i) Q) ≤ b) (P : Finset Plane) :
    F (L.tensorOn (∑ i ∈ s, μ i) P) ≤ b * exp (F.ghzRateOn L.support * log #s) := by
  classical
  obtain ⟨o, ho : o ∈ L.support⟩ := L.support.nonempty
  let Q := insert o {p ∈ P | p ∈ L.support}
  have : Nonempty Q := (insert_nonempty ..).to_subtype
  have inside : ∀ p ∈ Q, p ∈ L.support := by simp [Q, ho]
  calc _ ≤ F (L.tensorOn (∑ i ∈ s, μ i) Q) := apply_tensorOn_mono F (by simp +contextual [Q])
    _ ≤ b * exp (F.ghzRate ((↑) : Q → Plane) * log #s) := F.apply_sum_le _ s hb (h · · Q)
    _ ≤ _ := by grw [F.ghzRate_le_ghzRateOn fun p : Q => inside p p.2]
theorem apply_tensorOn_le_mul_exp (L : Layout Ω) {b : NNReal} (le : ∀ s, abv K (μ s) ≤ b) (P) :
    F (L.tensorOn μ P) ≤ b * exp (F.ghzRateOn L.support * log (card Ω)) := by
  classical
  rw [← univ_sum_single μ]
  refine apply_tensorOn_sum_le F univ _ b.coe_nonneg (fun s _ Q => ?_) P
  grw [F.isAsympMonotone.monotone (IsSimulatedBy.single ..).classOf_le, F.apply_scalar_le, le]
theorem size_le_exp (L : Layout Ω) (integral : ∀ s, abv K (μ s) ≤ 1) :
    L.size F μ ≤ exp (F.ghzRateOn L.support * log (card Ω)) :=
  ciSup_le (by simpa using apply_tensorOn_le_mul_exp F L integral)
theorem apply_tensorOn_le_size (P : Finset Plane) : F (L.tensorOn μ P) ≤ L.size F μ :=
  have ⟨_, le⟩ := Finite.exists_le (abv K ∘ μ)
  le_ciSup ⟨_, Set.forall_mem_range.2 (apply_tensorOn_le_mul_exp F L le)⟩ P
theorem size_smul_le (L : Layout Ω) (c : K) (μ : Ω → K) :
    L.size F (c • μ) ≤ abv K c * L.size F μ := ciSup_le fun P => by
  grw [tensorOn, classOf_smul, F.apply_add, F.apply_scalar_le, apply_tensorOn_le_size]
  bound
theorem tendsto_size (L : Layout Ω) (μ : Ω → K) :
    Tendsto (fun P => F (L.tensorOn μ P)) atTop (𝓝 (L.size F μ)) :=
  tendsto_atTop_ciSup (fun _ _ le => apply_tensorOn_mono F fun _ hp _ => le hp)
    ⟨_, Set.forall_mem_range.2 (apply_tensorOn_le_size F)⟩
instance : Finite (Setoid Ω) := .of_injective (fun Y => Y.r) fun _ _ => Setoid.eq_iff_rel_eq.2
theorem le_size_of_isSimulatedBy {κ : Partitions Plane Θ} [κ.HasFiniteSupport]
    (h : IsSimulatedBy κ ν L.partitionAt μ) : F (classOf κ ν) ≤ L.size F μ := by
  classical
  obtain ⟨P, support⟩ := κ.exists_restrict_eq
  let Q := P ∪ (Set.finite_range L.partitionAt.invFun).toFinset
  let r (p : Plane) := if p ∈ Q then p else L.partitionAt.invFun (L.partitionAt p)
  have same (p) : r p ∈ Q ∧ L.partitionAt (r p) = L.partitionAt p := by
    unfold r
    split <;> simp_all [Q, Function.apply_invFun_apply]
  have fixed : κ.push r ≤ κ.restrict P :=
    le_push_iff.2 fun p _ _ known => push_apply.1 known p (by simp [r, Q])
  have restricted : L.partitionAt.restrict Q ≤ L.partitionAt.push r :=
    le_push_iff.2 fun p _ _ known => (same p).2.le (restrict_apply.1 known (same p).1)
  have simulated : IsSimulatedBy κ ν (L.partitionAt.restrict Q) μ :=
    .trans (.of_le (fixed.trans_eq support)) (.trans (h.push r) (.of_le restricted))
  exact (F.isAsympMonotone.monotone simulated.classOf_le).trans (apply_tensorOn_le_size F Q)
theorem size_le_of_isSimulatedBy (h : IsSimulatedBy X.partitionAt ν L.partitionAt μ) :
    X.size F ν ≤ L.size F μ :=
  ciSup_le fun _ => le_size_of_isSimulatedBy F (.trans (.of_le le_restrict) h)
theorem comap_le_size {κ : Partitions W Ω} [κ.HasFiniteSupport] {y : W → Plane}
    (h : ∀ v, L.partitionAt (y v) ≤ κ v) : F.comap y (classOf κ μ) ≤ L.size F μ :=
  le_size_of_isSimulatedBy F (.of_le (le_push_iff.2 h))
theorem size_le_of_partitionAt (h : ∀ p s t, L.partitionAt p s t → L'.partitionAt p s t) :
    L'.size F μ ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.of_le h)
theorem size_eq_of_injective {f : Θ → Ω} (hf : f.Injective)
    (support : ∀ s, μ s ≠ 0 → s ∈ Set.range f) (coeff : ∀ t, ν t = μ (f t))
    (known : ∀ p s t, ν s ≠ 0 → ν t ≠ 0 → (L.partitionAt p (f s) (f t) ↔ X.partitionAt p s t)) :
    L.size F μ = X.size F ν :=
  have ⟨le, ge⟩ := IsSimulatedBy.and_of_injective hf support coeff known
  (size_le_of_isSimulatedBy F ge).antisymm (size_le_of_isSimulatedBy F le)
theorem size_ite_le_of_le_ker {E : Ω → Prop} [DecidablePred E] {p : Plane}
    (hE : L.partitionAt p ≤ .ker E) :
    L.size F (fun s => if E s then μ s else 0) ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.ite hE)
theorem size_prod (L : Layout Ω) (X : Layout Θ) (μ : Ω → K) (ν : Θ → K) :
    (L.prod X).size F ((Tensor.kron μ ν)) = L.size F μ * X.size F ν := by
  have product (P) : (L.prod X).tensorOn ((Tensor.kron μ ν)) P = L.tensorOn μ P + X.tensorOn ν P :=
    classOf_congr (.refl _) (by simp) (by simp [imp_and, forall_and])
  refine tendsto_nhds_unique (tendsto_size F _ ((Tensor.kron μ ν))) ?_
  simpa [product] using (tendsto_size F L μ).mul (tendsto_size F X ν)
theorem size_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (L : ∀ i, Layout (Ω i)) (μ : ∀ i, Ω i → K) (e : Θ ≃ ∀ i, Ω i)
    (known : ∀ p s t, X.partitionAt p s t ↔ ∀ i, (L i).partitionAt p (e s i) (e t i)) :
    X.size F (fun s => ∏ i, μ i (e s i)) = ∏ i, (L i).size F (μ i) := by
  have product (P) : X.tensorOn (fun s => ∏ i, μ i (e s i)) P = ∑ i, (L i).tensorOn (μ i) P :=
    (classOf_congr e (by simp) (by simp [known, forall_comm (α := ι)])).trans (classOf_pi ..)
  refine tendsto_nhds_unique (tendsto_size ..) ?_
  simpa [product] using tendsto_finsetProd _ fun i _ => tendsto_size F (L i) (μ i)
theorem size_pow (L : Layout Ω) (μ : Ω → K) (n : ℕ) :
    (L.pow n).size F (fun s => ∏ l, μ (s l)) = L.size F μ ^ n :=
  (size_eq_prod F (fun _ : Fin n => L) (fun _ => μ) (.refl _) fun _ _ _ => .rfl).trans (by simp)
section Mean
omit [Fintype Ω] [Fintype Θ]
variable {θ θ' : ℝ} {M M' : Layout Θ}
variable (θ θ' L L') in
abbrev mean : Partitions Plane Ω :=
  push (fun v : Plane × Plane => L.partitionAt v.1 ⊔ L'.partitionAt v.2) fun v => θ • v.1 + θ' • v.2
theorem mean_le {a b p Y} (eq : θ • a + θ' • b = p) (ha : L.partitionAt a ≤ Y)
    (hb : L'.partitionAt b ≤ Y) : L.mean L' θ θ' p ≤ Y :=
  fun _ _ known => sup_le ha hb (push_apply.1 known (a, b) eq)
theorem mean_le_comap (h : L.mean L' θ θ' ≤ L''.partitionAt) (f : Θ → Ω)
    (left : M.partitionAt ≤ (L.comap f).partitionAt)
    (right : M'.partitionAt ≤ (L'.comap f).partitionAt) :
    M.mean M' θ θ' ≤ (L''.comap f).partitionAt := by
  refine fun p _ _ known => h p (push_apply.2 fun (a, b) eq => ?_)
  exact mean_le eq ((left a).trans (Setoid.comap_monotone f le_sup_left))
    ((right b).trans (Setoid.comap_monotone f le_sup_right)) known
end Mean
theorem size_le_rpow_mul_rpow {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (h : L.mean L' θ θ' ≤ L''.partitionAt) : L''.size F μ ≤ L.size F μ ^ θ * L'.size F μ ^ θ' := by
  refine ciSup_le fun P => ?_
  let Leg := {v : P × Setoid Ω //
    ∃ a b, θ • a + θ' • b = (v.1 : Plane) ∧ L.partitionAt a ≤ v.2 ∧ L'.partitionAt b ≤ v.2}
  choose a b centre left right using fun v : Leg => v.2
  let T := classOf (fun v : Leg => v.1.2) μ
  have sees : L''.tensorOn μ P ≤ T.push (θ • a + θ' • b) := by
    refine IsSimulatedBy.of_le fun p s t same => ?_
    refine restrict_apply.2 fun hp => h p (push_apply.2 fun (x, y) eq => ?_)
    let join : Leg :=
      ⟨(⟨p, hp⟩, L.partitionAt x ⊔ L'.partitionAt y), x, y, eq, le_sup_left, le_sup_right⟩
    exact push_apply.1 same join (centre join)
  calc _ ≤ F.comap (θ • a + θ' • b) T := F.isAsympMonotone.monotone sees
    _ ≤ F.comap a T ^ θ * F.comap b T ^ θ' := F.comap_le_rpow_mul_rpow T a b hθ hθ' add_eq
    _ ≤ _ := by grw [comap_le_size F left, comap_le_size F right] <;>
      first | exact Real.rpow_nonneg (size_nonneg ..) _ | bound
theorem size_sum_le_mul_exp_rate_of_size_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, L.size F (μ i) ≤ b) :
    L.size F (∑ i ∈ s, μ i) ≤ b * exp (F.ghzRateOn L.support * log #s) :=
  ciSup_le <| apply_tensorOn_sum_le F s μ hb fun i hi Q =>
    (apply_tensorOn_le_size F Q).trans (h i hi)
theorem exp_le_size [Nonempty Ω] (discrete : ∀ p ∈ S, L.partitionAt p ≤ ⊥) :
    exp (F.ghzRateOn S * log (card Ω)) ≤ L.size F (1 : Ω → K) := by
  have carried (y : Σ n, Fin (n + 1) → S) :
      exp (F.ghzRate (y.2 · : _ → Plane) * log (card Ω)) ≤ L.size F 1 :=
    (F.comap_ghz ..).ge.trans (comap_le_size F fun i => discrete _ (y.2 i).2)
  have pos : 0 < L.size F 1 := (exp_pos _).trans_le (carried (Classical.arbitrary _))
  rw [← le_log_iff_exp_le pos, GeodesicFunctional.ghzRateOn, iSup_mul_of_nonneg (by positivity)]
  exact ciSup_le fun y => (le_log_iff_exp_le pos).2 (carried y)
theorem size_discreteOn [Nonempty Ω] (S) :
    (discreteOn S Ω).size F 1 = exp (F.ghzRateOn S * log (card Ω)) :=
  (size_le_exp F _ (by simp)).antisymm (exp_le_size F fun _ hp _ _ known => known hp)
theorem size_prod_discreteOn [Nonempty Θ] (L : Layout Ω) (μ : Ω → K) (S) :
    (L.prod (discreteOn S Θ)).size F (fun s => μ s.1) =
      L.size F μ * exp (F.ghzRateOn S * log (card Θ)) := by
  rw [← size_discreteOn, ← size_prod, kron_one]
end Layout
end Gaussian
end
end

-- New.Model.Gaussian.Layout.Comparison
section
open Finset Tensor Real Filter Topology Discrete
open Fintype (card)
namespace Gaussian.Layout
variable {K Ω ι : Type} [ValuedSeminormedRing K] [Fintype Ω]
    (F : GeodesicFunctional K)
  {L L' : Layout Ω} {μ : Ω → K} {b : ℝ}
theorem rpow_le_size_of_smul_add [F.IsHomogeneous] {t : ℝ} (ht : 0 < t) (c : Plane)
    (h : ∀ p, L'.partitionAt (t • p + c) ≤ L.partitionAt p) : L.size F μ ^ t ≤ L'.size F μ := by
  refine le_of_tendsto' ((tendsto_size F L μ).rpow_const (.inr ht.le)) fun P => ?_
  calc F (L.tensorOn μ P) ^ t = F.comap (t • · + c) (L.tensorOn μ P) := by
        simpa [F.comap_add_const] using!
          (GeodesicFunctional.IsHomogeneous.comap_smul (F := F) id _ ht).symm
    _ ≤ _ := comap_le_size F fun p => (h p).trans (Partitions.le_restrict p)
theorem size_le_of_add [F.IsHomogeneous] (c : Plane)
    (h : ∀ p, L'.partitionAt (p + c) ≤ L.partitionAt p) : L.size F μ ≤ L'.size F μ := by
  simpa using rpow_le_size_of_smul_add F one_pos c (by simpa using h)
theorem convexOn_size {E : Type} [AddCommMonoid E] [SMul ℝ E] {L : E → Layout Ω}
    (h : ∀ x y θ θ', θ + θ' = 1 → (L x).mean (L y) θ θ' ≤ (L (θ • x + θ' • y)).partitionAt) :
    ConvexOn ℝ .univ fun x => (L x).size F μ :=
  ⟨convex_univ, fun x _ y _ θ θ' hθ hθ' sum =>
    (size_le_rpow_mul_rpow F hθ hθ' sum (h x y θ θ' sum)).trans
      (geom_mean_le_arith_mean2_weighted hθ hθ' (size_nonneg ..) (size_nonneg ..) sum)⟩
theorem size_ite_le_of_compl {E : Ω → Prop} [DecidablePred E] (all : L.size F μ ≤ b)
    (rest : L.size F (fun s => if E s then 0 else μ s) ≤ b) :
    L.size F (fun s => if E s then μ s else 0) ≤ b * exp (F.ghzRateOn L.support * log 2) := by
  set ν := fun s => if E s then 0 else μ s
  have negative : L.size F ((-1 : K) • ν) ≤ b :=
    (size_smul_le F L (-1) ν).trans (by simpa using rest)
  calc _ = L.size F (∑ i, ![μ, (-1 : K) • ν] i) :=
        congrArg _ (funext fun s => by by_cases h : E s <;> simp [ν, h])
    _ ≤ _ := size_sum_le_mul_exp_rate_of_size_le F _ _ ((size_nonneg ..).trans all)
        fun i _ => by fin_cases i <;> assumption
variable [Fintype ι]
theorem size_le_of_types {T : ℕ → Type} [∀ n, DecidableEq (T n)]
    (τ : ∀ {n : ℕ}, (Fin n → Ω) → T n)
    (hτ : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Ω), τ (σ • s) = τ s) (hb : 0 ≤ b)
    (h : ∀ n (w : Fin n → Ω),
      (L.pow n).size F (fun s => if τ s = τ w then ∏ l, μ (s l) else 0) ≤ b ^ n) :
    L.size F μ ≤ b := by
  refine le_of_forall_pow_le_pow_mul_exp (c := 0)
    (d := F.ghzRateOn L.support * card Ω) hb fun n _ => ?_
  let types := univ.image (τ (n := n))
  have few : log #(types) ≤ card Ω * log (n + 1) := by
    simpa using log_natCast_le_log_natCast (card_image_le_of_smul hτ)
  calc L.size F μ ^ n
    _ = (L.pow n).size F (∑ i ∈ types, fun s => if τ s = i then ∏ l, μ (s l) else 0) := by
        simp [types, sum_fn, size_pow]
    _ ≤ b ^ n * exp (F.ghzRateOn L.support * log #(types)) :=
        size_sum_le_mul_exp_rate_of_size_le F _ _ (by positivity) (by simpa [types] using h n)
    _ ≤ _ := by
        grw [few, zero_add, mul_assoc]
        exact F.ghzRateOn_nonneg _
theorem size_ite_le_of_sum_nonneg {p : ι → Plane} {f : ι → Ω → ℤ}
    (knows : ∀ i, L.partitionAt (p i) ≤ .ker (f i)) (nonneg : ∀ s, μ s ≠ 0 → 0 ≤ ∑ i, f i s) :
    L.size F (fun s => if ∑ i, f i s = 0 then μ s else 0) ≤ L.size F μ := by
  classical
  let total {n} (s : Fin n → Ω) (i) := ∑ l, f i (s l)
  refine size_le_of_types F total (fun σ s => funext fun i => Equiv.sum_comp σ⁻¹ (f i ∘ s))
    (size_nonneg ..) fun n w => ?_
  have power (s : Fin n → Ω) : ∏ l, (if ∑ i, f i (s l) = 0 then μ (s l) else 0) =
      if ∑ i, total s i = 0 then ∏ l, μ (s l) else 0 := by
    by_cases zero : ∏ l, μ (s l) = 0
    · simp [Fintype.prod_ite_zero, zero]
    rw [sum_comm, Fintype.prod_ite_zero]
    simp [sum_eq_zero_iff_of_nonneg fun l hl => nonneg (s l) (zero <| prod_eq_zero hl ·)]
  simp only [power, ← size_pow]
  refine size_le_of_isSimulatedBy F (.of_eq fun t near => ?_)
  choose s support same using near
  have kept (q) : total (s q) = total w ∧ ∑ i, total w i = 0 := by
    grind [Function.mem_support.1 (support q)]
  have passes : total t = total w := funext fun i =>
    (sum_congr rfl fun l _ => knows i (same (p i) l)).trans (congrFun (kept _).1 i)
  simp [passes, (kept 0).2]
end Gaussian.Layout
end

-- New.Model.Geodesic.ValuedPoints.BaseChange
section
open Finset Filter Real
namespace Tensor
open TensorClass
variable {O O' V W A : Type} [CommRing O] [CommRing O'] [Algebra O O'] {v : ValuedPoint O'}
  [Fintype A] {g : V → W} {τ : Partitions W A}
namespace ValuedPoint
variable (v) in
noncomputable abbrev boundBaseChange : TensorClass O V × ℝ →+ TensorClass v.Ω V × ℝ :=
  (TensorClass.map (algebraMap O v.Ω)).prodMap (.id ℝ)
variable {p : TensorClass O V × ℝ} {B : Set (TensorClass O V × ℝ)}
variable (v B) in
def localLogBounds : Set (TensorClass O V × ℝ) := {p | (Tensor.IsAsympRestriction 0 {(v.boundBaseChange p)} (v.boundBaseChange '' B))}
theorem subset_localLogBounds : B ⊆ v.localLogBounds B :=
  fun _ h => isAsympRestriction_of_mem ⟨_, h, rfl⟩
theorem mem_localLogBounds_of_le {a b x} (hb : (b, x) ∈ v.localLogBounds B) (le : a ≤ b) :
    (a, x) ∈ v.localLogBounds B :=
  isAsympRestriction_mono hb (map_mono le) le_rfl
open scoped Pointwise in
theorem add_mem_localLogBounds {q B' C} (hp : p ∈ v.localLogBounds B) (hq : q ∈ v.localLogBounds B')
    (subset : B + B' ⊆ C) : p + q ∈ v.localLogBounds C := by
  have product := IsAsympRestriction.add hp hq
  rw [← map_add, ← Set.image_add] at product
  exact product.mono (Set.image_mono subset)
theorem exists_images_val_le {δ e : ℝ} {S : A → O}
    (hull : ImagesInHull δ e (v.boundBaseChange p) (v.boundBaseChange '' B))
    (hS : S ∈ (push g p.1).images τ) :
    ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass O V × ℝ) (R : J → A → O),
      Fintype.card J ≤ exp e ∧
      (∀ j, q j ∈ B) ∧
      (∀ j, R j ∈ (push g (q j).1).images τ) ∧
      ∀ (φ : A → O) (t : ℝ), (∀ j, (q j).2 ≤ t → φ ⬝ᵥ R j = 0) →
        v.val (algebraMap O O' (φ ⬝ᵥ S)) ≤ exp (p.2 + e - t) := by
  let f := algebraMap O v.Ω
  obtain ⟨J, _, _, D, few, mem, image, bound⟩ :=
    hull g τ (f ∘ S) ((images_push_map g).ge ⟨S, hS, rfl⟩)
  choose q mem extension using mem
  obtain rfl := funext extension
  choose R image D_eq using fun j => (images_push_map g).le (image j)
  refine ⟨J, _, q, R, few, mem, image, fun φ t vanishes => ?_⟩
  have form : mass (f ∘ φ) ≤ exp (0 : NNReal) := by simp [mass, v.norm_eq_zero]
  have term (j) : abv v.Ω (f ∘ φ ⬝ᵥ D j) < exp ((q j).2 - t) := by
    rw [← D_eq, ← RingHom.map_dotProduct, abv_algebraMap]
    obtain le | lt := le_or_gt (q j).2 t
    · simp [vanishes j le, exp_pos]
    · grw [v.le_one]
      simpa
  simpa [← RingHom.map_dotProduct, f] using! (bound _ 0 form (-t) term).le
end ValuedPoint
end Tensor
end

-- New.Model.Gaussian.Layout.TwistedProduct
section
open Tensor Real MulAction Partitions TopologicalSpace NonemptyCompacts NumberField
open Fintype (card)
namespace Gaussian.Layout
variable {K Ω M Γ : Type} [Field K] [NumberField K] [Fintype Ω]
  (F : GeodesicFunctional (𝓞 K)) {L : Layout Ω} {μ : Ω → 𝓞 K} {c : Ω → M} {o : Plane}
  {A B : NonemptyCompacts Plane}
theorem continuous_size_refineByFibres :
    Continuous fun S => (L.refineByFibres c S).size F μ := by
  refine continuous_of_convexOn (fun _ => size_nonneg ..) (fun S T le => ?monotone)
    (convexOn_size F fun S T a b sum p s t known => ⟨?old, fun hp => ?told⟩)
  case monotone =>
    exact size_le_of_partitionAt F fun _ _ _ known => ⟨known.1, fun hp => known.2 (le hp)⟩
  case old => exact mean_le (Convex.combo_self sum p) inf_le_left inf_le_left known
  case told =>
    obtain ⟨x, hx, y, hy, eq⟩ := mem_smul_add_smul.1 hp
    exact mean_le (Y := .ker c) eq (refineByFibres_le_ker hx) (refineByFibres_le_ker hy) known
variable [F.IsHomogeneous]
omit [Fintype Ω] in
variable (L c) in
abbrev twistedProd {Θ : Type} (Y : Layout (M × Θ)) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (Y.comap (.map c id))
section Twisted
variable (knows : L.partitionAt o ≤ .ker c) {Θ : Type} [Fintype Θ] {X : Layout Θ}
  {Y : Layout (M × Θ)} (slice : ∀ p a x y, Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y)
  (μ : Ω → 𝓞 K) (ν : Θ → 𝓞 K)
include knows slice
theorem size_mul_size_le_twisted_of_shrunk {θ : ℝ} (pos : 0 < θ) (le_one : θ ≤ 1)
    (near : ∀ p ∈ θ • X.support + (1 - θ) • {o}, L.partitionAt p ≤ .ker c) :
    L.size F μ * X.size F ν ≤ (L.twistedProd c Y).size F ((Tensor.kron μ ν)) := by
  set T := L.twistedProd c Y
  obtain zero | L_pos := (size_nonneg F L μ).eq_or_lt'
  · simp [zero, size_nonneg]
  let shrink (q : Plane) := θ • q + (1 - θ) • o
  let X' := on (θ • X.support + (1 - θ) • {o}) (X.partitionAt.push shrink)
  have dilated : X.size F ν ^ θ ≤ X'.size F ν :=
    rpow_le_size_of_smul_add F pos _ fun q x y known => partitionAt_of_mem_imp fun hq =>
      push_apply.1 (known (mem_smul_add_smul.2 ⟨q, hq, o, rfl, rfl⟩)) q rfl
  let vector := discreteOn {o} Θ
  have free : vector.size F ν ≤ 1 := by
    classical
    simpa [vector] using size_le_exp F vector fun _ => Valuation.one_apply_le_one _
  have at_centre (q) : (L.prod vector).partitionAt o ≤ (Y.comap (.map c id)).partitionAt q :=
    fun _ _ ⟨old, same⟩ => bot_le (a := Y.partitionAt q) (Prod.ext (knows old) (same rfl))
  have refines : (L.prod vector).mean T (1 - θ) θ ≤ (L.prod X').partitionAt := by
    intro p (s, x) (t, y) known
    have first : (L.comap Prod.fst).partitionAt p (s, x) (t, y) :=
      mean_le (by module) inf_le_left inf_le_left known
    have second (q) (eq : shrink q = p) : Y.partitionAt q (c s, x) (c t, y) :=
      mean_le ((add_comm ..).trans eq) (at_centre q) inf_le_right known
    exact ⟨first, fun hp => push_apply.2 fun q eq => slice q _ x y (near p hp first ▸ second q eq)⟩
  have convex := calc L.size F μ ^ (1 - θ) * (L.size F μ * X.size F ν) ^ θ
    _ = L.size F μ * X.size F ν ^ θ := by
        simp [mul_rpow, size_nonneg, ← mul_assoc, ← rpow_add L_pos]
    _ ≤ (L.prod X').size F ((Tensor.kron μ ν)) := by grw [size_prod, dilated]
    _ ≤ (L.prod vector).size F ((Tensor.kron μ ν)) ^ (1 - θ) * T.size F ((Tensor.kron μ ν)) ^ θ :=
        size_le_rpow_mul_rpow F (sub_nonneg.2 le_one) pos.le (sub_add_cancel ..) refines
    _ ≤ L.size F μ ^ (1 - θ) * T.size F ((Tensor.kron μ ν)) ^ θ := by
        grw [size_prod, free, mul_one] <;>
           first | exact mul_nonneg L_pos.le (size_nonneg ..) | exact rpow_nonneg (size_nonneg ..) _
  rwa [mul_le_mul_iff_right₀ (by positivity), rpow_le_rpow_iff (mul_nonneg L_pos.le (size_nonneg ..)) (size_nonneg ..) pos] at convex
theorem size_mul_size_le_twisted :
    L.size F μ * X.size F ν ≤ (L.twistedProd c Y).size F ((Tensor.kron μ ν)) := by
  let small (θ : ℝ) := θ • X.support + (1 - θ) • {o}
  let told (S) := ((L.twistedProd c Y).refineByFibres (c ·.1) S).size F ((Tensor.kron μ ν))
  have shrunk (θ) (hθ : θ ∈ Set.Ioc 0 1) := calc L.size F μ * X.size F ν
    _ ≤ (L.refineByFibres c (small θ)).size F μ * X.size F ν :=
        mul_le_mul_of_nonneg_right (size_le_of_partitionAt F fun _ _ _ => And.left) (size_nonneg ..)
    _ ≤ ((L.refineByFibres c (small θ)).twistedProd c Y).size F ((Tensor.kron μ ν)) :=
        size_mul_size_le_twisted_of_shrunk F (inf_le_left.trans knows) slice μ ν hθ.1 hθ.2
          fun _ => refineByFibres_le_ker
    _ ≤ told (small θ) :=
        size_le_of_partitionAt F fun _ _ _ ⟨⟨old, twist⟩, new⟩ => ⟨⟨old, new⟩, twist⟩
  calc _ ≤ told {o} := by
        simpa [small] using
          ContinuousWithinAt.closure_le (x := 0) (by simp) (by fun_prop)
            (((show Continuous told from continuous_size_refineByFibres F).comp
              (show Continuous small by unfold small; fun_prop)).continuousWithinAt) shrunk
    _ ≤ _ := size_le_of_partitionAt F fun _ _ _ known => ⟨known, by rintro rfl; exact knows known.1⟩
end Twisted
theorem size_refineByFibres_le_mul_exp_sub [Fintype M] [Nonempty M]
    (knows : ∀ p ∈ A, L.partitionAt p ≤ .ker c) (le : A ≤ B) : (L.refineByFibres c B).size F μ ≤
      L.size F μ * exp ((F.ghzRateOn B - F.ghzRateOn A) * log (card M)) := by
  let := (Fintype.equivFin M).addCommGroup
  let index (S) := discreteOn S M
  let Y := (L.comap Prod.snd).refineByFibres (fun (a, s) => a + c s) B
  have slice (p a s t) : Y.partitionAt p (a, s) (a, t) → (L.refineByFibres c B).partitionAt p s t :=
    .imp_right fun sum hp => add_left_cancel (sum hp)
  let N := (index A).twistedProd id Y
  let add : M × Ω ≃ M × Ω := .prodCongrLeft (.addRight <| c ·)
  have finer (p) : ∀ z z', ((index B).prod L).partitionAt p (add z) (add z') →
      N.partitionAt p z z' := by
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨sum : p ∈ B → a + c s = b + c t, old⟩
    exact ⟨fun hp => by simpa [show c s = c t from knows p hp old] using sum (le hp), old, sum⟩
  have sizes := calc (index A).size F 1 * (L.refineByFibres c B).size F μ
    _ ≤ N.size F ((Tensor.kron 1 μ)) := size_mul_size_le_twisted F (L := index A)
        (fun _ _ known => known A.nonempty.some_mem) slice ..
    _ ≤ ((index B).prod L).size F ((Tensor.kron 1 μ)) :=
        size_le_of_isSimulatedBy F (.of_equiv add (fun _ => rfl) finer)
    _ = (index B).size F 1 * L.size F μ := size_prod ..
  rwa [size_discreteOn, size_discreteOn, ← le_div_iff₀' (exp_pos _), mul_div_right_comm, ← exp_sub,
    ← sub_mul, mul_comm] at sizes
variable [Group Γ] [MulAction Γ M] [IsPretransitive Γ M]
variable (Γ) in
theorem exists_equiv_smul_eq (a₀ a : M) :
    ∃ e : M × stabilizer Γ a₀ ≃ Γ, ∀ z, e z • a = z.1 := by
  obtain ⟨g, rfl⟩ := exists_smul_eq Γ a a₀
  let all := Equiv.subtypeUnivEquiv (p := (· ∈ orbit Γ (g • a))) (by simp [orbit_eq_univ])
  let e := (orbitProdStabilizerEquivGroup Γ (g • a)).symm.trans (all.prodCongr (.refl _))
  have first (u) : (e u).1 = u • g • a := rfl
  exact ⟨e.symm.trans (.mulRight g), fun z => by simp [mul_smul, ← first]⟩
theorem size_mul_exp_le_size_refineByFibres_of_smul [Fintype M] [Nonempty M] [Fintype Γ]
    [MulAction Γ Ω] {c : Ω →[Γ] M} (knows : L.partitionAt o ≤ .ker c) (places : L.support ≤ B)
    (knownAt_smul : ∀ (g : Γ) p s t, L.partitionAt p s t ↔ L.partitionAt p (g • s) (g • t))
    (coeff_smul : ∀ (g : Γ) s, μ (g • s) = μ s) :
    L.size F μ * exp ((F.ghzRateOn (B ⊔ A) - F.ghzRateOn B) * log (card M)) ≤
      (L.refineByFibres c A).size F μ := by
  classical
  inhabit M
  let H := stabilizer Γ (default : M)
  choose e first using exists_equiv_smul_eq Γ (default : M)
  let key (z : Ω × M × H) := e (c z.1) z.2
  let X := (discreteOn (B ⊔ A) M).prod (discreteOn B H)
  let Y := ((discreteOn A M).comap fun (_, b, _) => b).refineByFibres (fun (a, x) => e a x) B
  have slice (p a x y) : Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y := by
    simp +contextual [X, Y, or_imp]
  let move : Ω × M × H ≃ Ω × Γ :=
    ((Equiv.refl Ω).prodShear (e <| c ·)).trans (.prodCongrLeft toPerm)
  let N := L.twistedProd c Y
  let P := (L.refineByFibres c A).prod (discreteOn B Γ)
  have finer (p z z') : P.partitionAt p (move z) (move z') → N.partitionAt p z z' := by
    rintro ⟨⟨moved : L.partitionAt p (key z • z.1) (key z' • z'.1),
      label : p ∈ A → c (key z • z.1) = c (key z' • z'.1)⟩, same : p ∈ B → key z = key z'⟩
    simp only [key, map_smul, first] at label
    refine ⟨partitionAt_of_mem_imp fun place => ?_, label, same⟩
    rwa [same (places place), ← knownAt_smul] at moved
  have sizes := calc L.size F μ * (exp (F.ghzRateOn (B ⊔ A) * log (card M)) *
        exp (F.ghzRateOn B * log (card H)))
    _ = L.size F μ * X.size F ((Tensor.kron 1 1)) := by
        rw [← size_discreteOn, ← size_discreteOn, size_prod]
    _ ≤ N.size F ((Tensor.kron μ ((Tensor.kron 1 1)))) := size_mul_size_le_twisted F knows slice ..
    _ ≤ P.size F (μ ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv move (fun z => by simpa using! (coeff_smul (key z) z.1).symm) finer
    _ = (L.refineByFibres c A).size F μ * exp (F.ghzRateOn B * log (card (M × H))) :=
        Fintype.card_congr (e default) ▸ size_prod_discreteOn ..
  rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  simpa [log_mul, mul_add, exp_add, ← mul_assoc, exp_pos] using sizes
end Gaussian.Layout
end

-- New.Model.Geodesic.ValuedPoints.AdelicLogBounds
section
abbrev sourceTypeUp1001.{u} {α : Sort u} (_ : α) : Sort u := α
open Finset Filter Real NumberField
open scoped Pointwise
namespace Tensor
open TensorClass ValuedPoint
variable {K P W : Type} [Field K] [NumberField K]
variable (K) in
structure WeightedValuedPoints where
  {ι : Type}
  [fintype : Fintype ι]
  {O' : Type}
  [commRing : CommRing O']
  [algebra : Algebra (𝓞 K) O']
  valuedPoint : ι → ValuedPoint O'
  weight : ι → ℝ
  sum_weight : ∑ i, weight i = 1
  massCoeff : ℝ
  product_formula {z : 𝓞 K} {y : ι → ℝ} {h : ℝ} :
      z ≠ 0 → (∀ i, (valuedPoint i).val (algebraMap (𝓞 K) O' z) ≤ exp (y i)) →
    ‖z‖ ≤ exp h →
    0 ≤ ∑ i, weight i * y i + massCoeff * h
instance srcUp10011 : sourceTypeUp1001 (@WeightedValuedPoints.fintype) := @WeightedValuedPoints.fintype
instance srcUp10012 : sourceTypeUp1001 (@WeightedValuedPoints.commRing) := @WeightedValuedPoints.commRing
instance srcUp10013 : sourceTypeUp1001 (@WeightedValuedPoints.algebra) := @WeightedValuedPoints.algebra
@[simp] alias auxUp10014 := WeightedValuedPoints.sum_weight
namespace WeightedValuedPoints
variable {𝒱 : WeightedValuedPoints K} {B : Set (TensorClass (𝓞 K) P × ℝ)} {a : TensorClass (𝓞 K) P}
    {h p : ℝ} {q : TensorClass (𝓞 K) P × ℝ}
variable (𝒱 B) in
def adelicLogBounds : Set (TensorClass (𝓞 K) P × ℝ) := {q | ∃ h, q.1.mass ≤ exp h ∧ ∃ u : _ → ℝ,
  (∀ i, (q.1, u i) ∈ (𝒱.valuedPoint i).localLogBounds B) ∧
    ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h = q.2}
theorem add_massCoeff_mul_mem_adelicLogBounds (ha : (a, p) ∈ B)
    (mass_le : a.mass ≤ exp h) : (a, p + 𝒱.massCoeff * h) ∈ 𝒱.adelicLogBounds B :=
  ⟨h, mass_le, fun _ => p, fun _ => subset_localLogBounds ha, by simp [← sum_mul]⟩
theorem zero_mem_adelicLogBounds (zero : 0 ∈ B) : 0 ∈ 𝒱.adelicLogBounds B := by
  simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds (h := 0) zero mass_zero_le
theorem add_mem_adelicLogBounds {q' B' C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (hq' : q' ∈ 𝒱.adelicLogBounds B') (subset : B + B' ⊆ C) : q + q' ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨⟨h, mass_le, u, rel, eq⟩, h', mass_le', u', rel', eq'⟩ := And.intro hq hq'
  exact ⟨_, mass_add_le_exp mass_le mass_le', u + u',
    fun i => add_mem_localLogBounds (rel i) (rel' i) subset,
    by simp [← eq, ← eq', mul_add, sum_add_distrib, add_add_add_comm]⟩
theorem push_mem_adelicLogBounds {ρ : P → W} {C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (.push ρ q.1, q.2) ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨h, mass_le, u, rel, eq⟩ := hq
  refine ⟨h, by rwa [mass_push], u, fun i => ?_, eq⟩
  let v := 𝒱.valuedPoint i
  have lifted (q) (hq : q ∈ B) :
      (.push ρ (q.1.map (algebraMap (𝓞 K) v.Ω)), q.2) ∈ v.boundBaseChange '' C :=
    ⟨_, maps q hq, by simp⟩
  simpa [localLogBounds] using isAsympRestriction_push (rel i) (Set.forall_mem_image.2 lifted)
theorem exists_finite_of_isAsympRestriction (hq : (Tensor.IsAsympRestriction 0 {q} (𝒱.adelicLogBounds B))) :
    ∃ Z ⊆ B, Z.Finite ∧ (Tensor.IsAsympRestriction 0 {q} (𝒱.adelicLogBounds Z)) := by
  obtain ⟨Y, adelic, hY, below⟩ := hq.exists_finite
  have := hY.to_subtype
  choose h mass_le u rel eq using fun y : Y => adelic y.2
  choose Z subset finite enough using
    fun y i => Set.exists_subset_image_finite_and.1 (rel y i).exists_finite
  have part (y : Y) : y.1 ∈ 𝒱.adelicLogBounds (⋃ y, ⋃ i, Z y i) := ⟨h y, mass_le y, u y,
    fun i => (enough y i).mono (Set.image_mono (Set.subset_iUnion₂ (s := Z) y i)), eq y⟩
  exact ⟨_, Set.iUnion₂_subset subset, Set.finite_iUnion fun y => Set.finite_iUnion (finite y),
    below.mono fun y hy => part ⟨y, hy⟩⟩
theorem imagesInHull_of_forall_valuedPoint {u : 𝒱.ι → ℝ} {δ e e' : ℝ}
    (mass_le : a.mass ≤ exp h)
    (local_hull : ∀ i, ImagesInHull δ e ((𝒱.valuedPoint i).boundBaseChange (a, u i))
      ((𝒱.valuedPoint i).boundBaseChange '' B)) (lt : log (Fintype.card 𝒱.ι) + e < e') :
    ImagesInHull 𝒱.massCoeff e' (a, ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h) B := by
  intro W A _ g τ S hS
  choose J _ q R few mem image bound using
    fun i => exists_images_val_le (local_hull i) hS
  have total : Fintype.card (Σ i, J i) ≤ exp e' := by
    grw [card_sigma_le_exp (le_exp_log _) few, lt]
  refine ⟨Σ i, J i, _, Sigma.uncurry q, Sigma.uncurry R, total, Sigma.forall.2 mem,
    Sigma.forall.2 image, fun φ c hφ => forall_abv_lt_exp_iff.2 fun vanishes => ?_⟩
  set t := ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h + e' + 𝒱.massCoeff * c
  have local_le (i) : (𝒱.valuedPoint i).val (algebraMap (𝓞 K) _ (φ ⬝ᵥ S)) ≤ exp (u i + e - t) :=
    bound i φ t fun j => vanishes ⟨i, j⟩
  have norm_le : ‖φ ⬝ᵥ S‖ ≤ exp (c + h) := norm_dotProduct_le_exp hφ (by rwa [mass_push]) hS
  by_contra ne
  have nonneg := calc 0
    _ ≤ ∑ i, 𝒱.weight i * (u i + e - t) + 𝒱.massCoeff * (c + h) :=
      𝒱.product_formula ne local_le norm_le
    _ = e - e' := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_weight]
      ring
  linarith [log_natCast_nonneg (Fintype.card 𝒱.ι)]
theorem isAsympRestriction_massCoeff_of_adelicLogBounds (hq : (Tensor.IsAsympRestriction 0 {q} (𝒱.adelicLogBounds B))) :
    IsAsympRestriction 𝒱.massCoeff {q} B := by
  obtain ⟨Z, subset, hZ, enough⟩ := exists_finite_of_isAsympRestriction hq
  obtain ⟨Y, adelic, hY, below : (Tensor.IsAsympRestriction 0 {q} Y)⟩ := enough.exists_finite
  suffices IsAsympRestriction 𝒱.massCoeff Y Z by simpa using (below.trans_add this).mono subset
  choose! h mass_le u rel eq using fun y (hy : y ∈ Y) => adelic hy
  let lift (i) (y : TensorClass (𝓞 K) P × ℝ) := (𝒱.valuedPoint i).boundBaseChange (y.1, u y i)
  have approx (i) : IsAsympRestriction 0 (lift i '' Y) ((𝒱.valuedPoint i).boundBaseChange '' Z) :=
    .of_forall (hY.image _) (Set.forall_mem_image.2 (rel · · i))
  refine ⟨Z, le_rfl, hZ, fun ε hε => ?_⟩
  choose D hull using fun i => (approx i).exists_forall_imagesInHull hε
  obtain ⟨D', le : ∀ i, D i ≤ D'⟩ := Finite.exists_le D
  refine ⟨log (Fintype.card 𝒱.ι) + D' + 1, fun k _ product => ?_⟩
  obtain ⟨y, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 product
  have local_hull (i) : ImagesInHull (0 + ε) (ε * k + D') ((𝒱.valuedPoint i).boundBaseChange
      (∑ l, (y l).1, ∑ l, u (y l) i)) ((𝒱.valuedPoint i).boundBaseChange '' (k • Z)) := by
    rw [prod_mk_sum, map_sum, Set.image_nsmul]
    refine (hull i k _ ?_).mono le_rfl (by grw [le i]) le_rfl
    exact Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨y l, mem l, rfl⟩, rfl⟩
  have total : (∑ l, (y l).1).mass ≤ exp (∑ l, h (y l)) :=
    mass_sum_le_exp fun l => mass_le _ (mem l)
  have sum_eq : ∑ l, y l =
      (∑ l, (y l).1, ∑ i, 𝒱.weight i * ∑ l, u (y l) i + 𝒱.massCoeff * ∑ l, h (y l)) := by
    simp [mul_sum, sum_comm (γ := 𝒱.ι), ← sum_add_distrib, eq, mem, prod_mk_sum]
  rw [sum_eq]
  exact (imagesInHull_of_forall_valuedPoint total local_hull (by linarith)).mono
    (le_add_of_nonneg_right hε.le) le_rfl le_rfl
end WeightedValuedPoints
noncomputable def Functional.adelicLogBounds (F : Functional (𝓞 K) P) (𝒱 : WeightedValuedPoints K) :
    AddSubmonoid (TensorClass (𝓞 K) P × ℝ) where
  carrier := 𝒱.adelicLogBounds F.logBounds
  zero_mem' := 𝒱.zero_mem_adelicLogBounds (zero_mem _); add_mem' hy hy' := 𝒱.add_mem_adelicLogBounds hy hy' (by simp)
end Tensor
end

-- New.Model.Geodesic.ValuedPoints.ExactMetric
section
open Filter Topology Finset Function Real
namespace Tensor.Functional
open RandomPoint
open Fintype (card)
variable {O : Type} [ValuedSeminormedRing O] {ν : Seminorm ℝ Plane} {c d e x ε : ℝ} {v : Plane}
  {U : Set (TensorClass O Plane × ℝ)}
variable (U) in
def translatesObey : Set (Functional O Plane) := {f | ∀ a, U ⊆ (f.comap (· + a)).logBounds}
theorem isClosed_translatesObey : IsClosed (translatesObey U) := by
  simp only [translatesObey, Set.subset_def, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (Functional.continuous_apply _) continuous_const
variable (O x v) in
noncomputable abbrev lengthBound : TensorClass O Plane × ℝ := (.wire O 0 v, x * log 2)
theorem lengthBound_mem_logBounds {f : Functional O Plane} {p} :
    lengthBound O x v ∈ (f.comap (· + p)).logBounds ↔ f.dist p (p + v) ≤ x := by
  simp [add_comm v, log_pos]
variable (ν U) in
def IsLong (c : ℝ) : Prop := ∀ (B : Type) [Fintype B] (p v : B → Plane),
  ∃ f ∈ translatesObey U, ∑ b, (ν (v b) - c) ≤ ∑ b, f.dist (p b) (p b + v b)
theorem IsLong.of_pos (h : IsLong ν U c) (hε : 0 < ε) : IsLong ν U ε := by
  intro B _ p v
  classical
  obtain ⟨N, large⟩ := exists_lt_nsmul hε |c|
  have : NeZero N := ⟨by rintro rfl; simpa using large.not_ge⟩
  let a (k : B → Fin N) := ∑ b, (k b).val • v b
  let Line (b : B) := {b' // b' ≠ b} → Fin N
  let start (b) (r : Line b) := p b + ∑ b', (r b').val • v b'.1
  have lines (b) (g : Plane → ℝ) :
      ∑ k, g (p b + a k) = ∑ r, ∑ j ∈ range N, g (start b r + j • v b) := by
    rw [sum_comm, sum_range, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (.funSplitAt b _) _ _ fun k => ?_
    simp [a, start, Fintype.sum_eq_add_sum_subtype_ne _ b, add_comm, add_left_comm]
  obtain ⟨f, hf, long⟩ := h (Σ b, Line b) (Sigma.uncurry start) (N • v ·.1)
  have chain (x w n) :
      f.dist x (x + n • w) ≤ ∑ j ∈ range n, f.dist (x + j • w) (x + j • w + w) := by
    induction n with
    | zero => simp
    | succ n ih => grw [sum_range_succ, ← ih, ← f.dist_triangle, succ_nsmul, add_assoc]
  let slack (b x) := f.dist x (x + v b) - (ν (v b) - ε)
  have mean := calc ∑ _k : B → Fin N, 0
    _ ≤ ∑ b, ∑ r, (f.dist (start b r) (start b r + N • v b) - N * (ν (v b) - ε)) := by
        grw [le_abs_self c, large.le] at long
        simpa [Fintype.sum_sigma, ← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, ← mul_sub]
          using! long
    _ ≤ ∑ b, ∑ r, ∑ j ∈ range N, slack b (start b r + j • v b) := by
        grw [chain]
        simp [slack, mul_sub]
    _ = ∑ k, ∑ b, slack b (p b + a k) := by simp only [← lines, sum_comm (γ := B)]
  obtain ⟨k, -, le⟩ := exists_le_of_sum_le univ_nonempty mean
  exact ⟨f.comap (· + a k), fun a' => by simpa [comp_def, add_assoc] using hf (a' + a k),
    by simpa [slack, add_right_comm] using le⟩
theorem IsLong.insert_half (h : IsLong ν (insert (lengthBound O (2 * x) (v + v)) U) c)
    (near : lengthBound O d v ∈ U) : IsLong ν (insert (lengthBound O x v) U) (c + d) := by
  intro B _ p w
  obtain ⟨f, hf, long⟩ := h B p w
  obtain ⟨E, hE⟩ := f.exists_isMeanExtension
  have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let m (p : Plane) := along p (p + v) (1 / 2)
  have middle (p) : E.IsBetween (1 / 2) (of p) (m p) (of (p + v)) := hE.isBetween_along half ..
  refine ⟨E.comap m, fun a => Set.insert_subset ?new fun y hy => ?old, ?long⟩
  case new =>
    have backwards : E.IsBetween (1 / 2) (of (a + v)) (m a) (of a) := by
      constructor <;> rw [E.dist_comm, E.dist_comm (of (a + v))] <;>
        linarith [(middle a).left, (middle a).right]
    have halved : (E.comap m).dist a (a + v) ≤ x := by
      grw [dist_comap, E.dist_le_of_isBetween half backwards (middle _), dist_self, hE.dist_of, add_assoc, lengthBound_mem_logBounds.1 (hf a (.inl rfl))]
      linarith
    exact lengthBound_mem_logBounds.2 halved
  case old =>
    simpa [m, comp_def, add_assoc, ← add_mul] using
      hE.comap_along_le half (hf a (.inr hy)) (hf (a + v) (.inr hy))
  case long =>
    have moved (p) : E.dist (of p) (m p) ≤ 1 / 2 * d := by
      grw [(middle p).left, hE.dist_of, lengthBound_mem_logBounds.1 (hf p (.inr near))]
    have shorter (p q) : f.dist p q ≤ E.dist (m p) (m q) + d := by
      grw [← hE.dist_of, E.dist_triangle _ (m q), E.dist_triangle _ (m p), moved,
        E.dist_comm _ (of q), moved]
      linarith
    grw [shorter] at long
    simpa [sum_add_distrib, mul_add, ← sub_sub] using long
variable (long : IsLong ν U c) (short : ∀ v, lengthBound O (ν v + e) v ∈ U)
include long short
theorem IsLong.insert_div_pow (pos : 0 < c) (n : ℕ) (v) :
    IsLong ν (insert (lengthBound O (ν v + e / 2 ^ n) v) U) c := by
  induction n generalizing v with
  | zero => simpa [short]
  | succ n ih =>
    have double : ν (v + v) + e / 2 ^ n = 2 * (ν v + e / 2 ^ (n + 1)) := by
      simp [← two_smul ℝ v, map_smul_eq_mul, pow_succ, field]
    exact (insert_half (double ▸ ih (v + v)) (short v)).of_pos pos
theorem IsLong.exists_forall_abs_sub_le (hε : 0 < ε) {B : Type} [Fintype B] (p v : B → Plane) :
    ∃ f ∈ translatesObey U, ∀ b, |f.dist (p b) (p b + v b) - ν (v b)| ≤ ε := by
  classical
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (2 * card B + 1)
  obtain ⟨n, excess⟩ : ∃ n : ℕ, e / 2 ^ n ≤ δ :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop e).eventually_le_const hδ
      |>.exists
  let bound (b) := lengthBound O (ν (v b) + e / 2 ^ n) (v b)
  have sharp (J : Finset B) : IsLong ν (bound '' J ∪ U) δ := by
    induction J using Finset.induction_on with
    | empty => simpa using long.of_pos hδ
    | insert b J _ ih =>
      simpa [Set.image_insert_eq, Set.insert_union] using
        ih.insert_div_pow (.inr <| short ·) hδ n (v b)
  obtain ⟨f, hf, total⟩ := sharp univ B p v
  let slack (b) := ν (v b) + δ - f.dist (p b) (p b + v b)
  have nonneg (b) : 0 ≤ slack b := by
    grw [sub_nonneg, ← excess]
    exact lengthBound_mem_logBounds.1 (hf (p b) (.inl ⟨b, by simp, rfl⟩))
  have sum_le : ∑ b, slack b ≤ 2 * card B * δ := by
    simp [slack, sum_add_distrib] at total ⊢
    linarith
  refine ⟨f, fun a => Set.subset_union_right.trans (hf a), fun b => ?_⟩
  have le : slack b ≤ ∑ b, slack b := single_le_sum (fun b _ => nonneg b) (mem_univ b)
  exact abs_le.2 ⟨by linarith, by linarith [nonneg b]⟩
theorem IsLong.exists_dist_eq :
    ∃ H : Functional O Plane, U ⊆ H.logBounds ∧ ∀ p q, H.dist p q = ν (q - p) := by
  have compact : IsCompact (translatesObey U) :=
    isCompact_of_dist_le isClosed_translatesObey 0 fun p =>
      ⟨_, fun f hf => by simpa using lengthBound_mem_logBounds.1 (hf 0 (short p))⟩
  let error (f : Functional O Plane) (s : Plane × Plane) := f.dist s.1 (s.1 + s.2) - ν s.2
  have limit : 0 ∈ closure (error '' translatesObey U) := by
    have basis := (Metric.nhds_basis_closedBall (x := (0 : ℝ))).pi_self (ι := Plane × Plane)
    rw [← nhds_pi] at basis
    refine (mem_closure_iff_nhds_basis basis).2 fun (J, ε) ⟨finite, hε⟩ => ?_
    have := finite.fintype
    obtain ⟨f, hf, close⟩ := long.exists_forall_abs_sub_le short hε (B := J) (·.1.1) (·.1.2)
    exact ⟨_, ⟨f, hf, rfl⟩, fun t ht => mem_closedBall_zero_iff.2 (close ⟨t, ht⟩)⟩
  obtain ⟨H, hH, zero⟩ := (compact.image (show Continuous error from continuous_pi fun s =>
    (continuous_dist s.1 (s.1 + s.2)).sub continuous_const)).isClosed.closure_subset limit
  refine ⟨H, by simpa using hH 0, fun p q => ?_⟩
  simpa [error, sub_eq_zero] using congrFun zero (p, q - p)
end Tensor.Functional
end

-- New.Model.Geodesic.ValuedPoints.Segments
section
open Finset Filter Function Real BigOperators NumberField
open Fintype (card)
open scoped Pointwise
namespace Tensor
open TensorClass AddSubmonoid
variable {K P A : Type} [Field K] [NumberField K] [Fintype A] {𝒱 : WeightedValuedPoints K}
  {C : Set (TensorClass (𝓞 K) P × ℝ)} {s : TensorClass (𝓞 K) P} {x δ : ℝ}
def positionwiseLogBounds (D : A → Set (TensorClass (𝓞 K) P × ℝ)) :
    Set (TensorClass (𝓞 K) (A → P) × ℝ) :=
  {q | ∃ x : A → ℝ, (∀ a, (Tensor.IsAsympRestriction 0 {(.push (· a) q.1, x a)} (D a))) ∧ ∑ a, x a = q.2}
theorem positionwiseLogBounds_add_subset {D D' : A → Set (TensorClass (𝓞 K) P × ℝ)} :
    positionwiseLogBounds D + positionwiseLogBounds D' ⊆ positionwiseLogBounds (D + D') := by
  rintro _ ⟨_, ⟨x, costs, eq⟩, _, ⟨x', costs', eq'⟩, rfl⟩
  exact ⟨x + x', fun a => by simpa using (costs a).add (costs' a),
    by simp [sum_add_distrib, eq, eq']⟩
variable (𝒱 P A) in
noncomputable def wordBounds :
    AddSubmonoid (TensorClass (𝓞 K) (A → P) × ℝ × (A → Set (TensorClass (𝓞 K) P × ℝ))) where
  carrier := {(S, x, D) | (Tensor.IsAsympRestriction 0 {(S, x)} (𝒱.adelicLogBounds (positionwiseLogBounds D)))}
  zero_mem' := isAsympRestriction_of_mem
    (𝒱.zero_mem_adelicLogBounds ⟨0, fun _ => isAsympRestriction_of_mem (by simp), by simp⟩); add_mem' := fun {_ _} hp hq => (IsAsympRestriction.add hp hq).mono <| Set.add_subset_iff.2
    fun _ hu _ hv => 𝒱.add_mem_adelicLogBounds hu hv positionwiseLogBounds_add_subset
open MeasureTheory ProbabilityTheory in
theorem isAsympRestriction_of_mem_wordBounds [Nonempty A]
    (h : (.push (const A) s, card A * x, const A C) ∈ wordBounds P A 𝒱)
    (small : 𝒱.massCoeff ≤ card A * δ) : IsAsympRestriction δ {(s, x)} C := by
  suffices below : IsAsympRestriction δ {(s, x)} {r | (Tensor.IsAsympRestriction 0 {r} C)} from below.trans fun _ => id
  let t := (card A : ℝ)⁻¹
  have exponent : t * 𝒱.massCoeff ≤ δ := (inv_mul_le_iff₀ (by positivity)).2 small
  have scaled : IsAsympRestriction δ {(.push (const A) s, x)}
      (scaleLogBound (𝓞 K) _ t '' positionwiseLogBounds (const A C)) := by
    simpa [t] using (𝒱.isAsympRestriction_massCoeff_of_adelicLogBounds h).scale
      (by positivity) exponent
  let : MeasurableSpace A := ⊤
  refine scaled.of_outcomes (uniformOn .univ) (ev := fun a => (· a)) (fun _ => rfl) ?_
  rintro _ ⟨q, ⟨y, costs, eq⟩, rfl⟩
  have mean : ∫ a, y a ∂uniformOn .univ = t * q.2 := by
    simp [integral_fintype, measureReal_def, uniformOn_univ, ← eq, mul_sum, t]
  exact ⟨y, .of_finite, mean, costs, Set.toFinite _⟩
theorem Functional.le_exp_of_forall_mem_wordBounds (F : Functional (𝓞 K) P) (hC : C.Finite)
    (valued : C ⊆ F.logBounds) (c : ℝ)
    (h : ∀ (A : Type) [Fintype A], c ≤ card A → ∃ T > (0 : ℕ),
      (.push (const A) (T • s), card A * (T • x), const A (T • C)) ∈ wordBounds P A 𝒱) :
    F s ≤ exp x := by
  suffices rel : (Tensor.IsAsympRestriction 0 {(s, x)} (insert 0 C)) from
    (F.isAsympMonotone.le_exp rel (Set.insert_subset (zero_mem _) valued) :)
  refine .of_forall_pos (hC.insert 0) fun δ hδ => ?_
  obtain ⟨n, large⟩ := exists_nat_ge (max (𝒱.massCoeff / δ) c)
  let A := Fin (n + 1)
  obtain ⟨small, long⟩ : 𝒱.massCoeff ≤ card A * δ ∧ c ≤ card A := by
    simpa only [max_le_iff, div_le_iff₀ hδ] using large.trans (by simp [A])
  obtain ⟨T, pos, power⟩ := h A long
  exact .of_nsmul_of_finite (isAsympRestriction_of_mem_wordBounds power small) pos hC
theorem sum_push_update_mem_wordBounds [DecidableEq A] (cheap : (Tensor.IsAsympRestriction 0 {(s, x)} (𝒱.adelicLogBounds C))) (u) :
    (∑ a, .push (update u a) s, card A * x, const A C) ∈ wordBounds P A 𝒱 := by
  have moved (a q) (hq : q ∈ C) :
      (.push (update u a) q.1, q.2) ∈ positionwiseLogBounds (Pi.single a C) := by
    refine ⟨Pi.single a q.2, fun a' => ?_, by simp⟩
    obtain rfl | ne := eq_or_ne a' a
    ·
      simpa [push_push, comp_def, ← Function.id_def] using isAsympRestriction_of_mem hq
    ·
      simpa [push_push, comp_def, ne] using! push_const_isAsympRestriction_scalar_one ..
  have copy (a) : (.push (update u a) s, x, Pi.single a C) ∈ wordBounds P A 𝒱 :=
    isAsympRestriction_push cheap fun _ priced => 𝒱.push_mem_adelicLogBounds priced (moved a)
  simpa [← prod_mk_sum, univ_sum_single fun _ => C] using! sum_mem fun a (_ : a ∈ univ) => copy a
theorem mem_wordBounds_of_forall_mem {S : TensorClass (𝓞 K) (A → P)} {h} {y : A → ℝ}
    (mass_le : S.mass ≤ exp h) (shown : ∀ a, (.push (· a) S, y a) ∈ C) :
    (S, ∑ a, y a + 𝒱.massCoeff * h, const A C) ∈ wordBounds P A 𝒱 :=
  isAsympRestriction_of_mem (𝒱.add_massCoeff_mul_mem_adelicLogBounds
    ⟨y, (isAsympRestriction_of_mem <| shown ·), rfl⟩ mass_le)
section Weaving
variable (F : Functional (𝓞 K) P) {B : Type} [Fintype B] {p q start stop : B → P}
  {ℓ : B → ℝ}
  (through : ∀ b, ∀ x ∈ Set.range p ∪ .range q, F.dist (start b) x + F.dist x (stop b) ≤ ℓ b)
  (along : ∀ b, F.dist (start b) (p b) + F.dist (p b) (q b) + F.dist (q b) (stop b) ≤ ℓ b)
include through along
theorem Functional.exists_finite_logBounds_wires [DecidableEq B] :
    let bound (c x) := (∑ b, (wire (𝓞 K) (start b) (if c = b then p b else x) +
      wire (𝓞 K) (if c = b then q b else x) (stop b)), (∑ b, ℓ b - F.dist (p c) (q c)) * log 2)
    ∃ C ⊆ ↑F.logBounds, Set.Finite C ∧ ∀ c, ∀ x ∈ Set.range p ∪ .range q, bound c x ∈ C := by
  intro bound
  suffices valid : ∀ c ∈ Set.univ, ∀ x ∈ Set.range p ∪ .range q, bound c x ∈ F.logBounds from
    ⟨_, Set.image2_subset_iff.2 valid, .image2 bound Set.finite_univ (Set.toFinite _),
      fun _ _ => Set.mem_image2_of_mem trivial⟩
  intro c _ x hx
  have pair (b) : F.dist (start b) (if c = b then p b else x) +
      F.dist (if c = b then q b else x) (stop b) ≤
        ℓ b - if c = b then F.dist (p b) (q b) else 0 := by
    split_ifs
    · linarith [along b]
    · linarith [through b x hx]
  simpa [bound, ← exp_add, ← exp_sum, ← add_mul, ← sum_mul, log_pos] using
    sum_le_sum fun b (_ : b ∈ univ) => pair b
open Weave Arrangement
variable
  (cheap : (Tensor.IsAsympRestriction 0 {(∑ b, wire (𝓞 K) (p b) (q b),
    (∑ b, F.dist (p b) (q b) - 2 * card B) * log 2)} (F.adelicLogBounds 𝒱)))
include cheap
theorem Functional.exists_finite_jumps_add_moves_mem [DecidableEq B] :
    ∃ D ⊆ ↑F.logBounds, Set.Finite D ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A], 2 * card B * 𝒱.massCoeff ≤ card A →
      ∀ ω : Arrangement A B,
      let jumps := ∑ b, (wire (𝓞 K) (const A (start b)) (ω.pathEnd p q b (p b)) +
        wire (𝓞 K) (ω.pathEnd p q b (q b)) (const A (stop b)))
      let moves := ∑ a, .push (update (ω.word p q) a) (∑ b, wire (𝓞 K) (p b) (q b))
      let len (b) := F.dist (p b) (q b)
      let surplus := card A * ∑ b, len b - card B * ∑ a, len (ω.colour a)
      (card B • jumps + moves, (card A * (card B * (∑ b, ℓ b - 1)) + surplus) * log 2, const A D) ∈
        wordBounds P A 𝒱 := by
  obtain ⟨goods, valued, finite, enough⟩ := 𝒱.exists_finite_of_isAsympRestriction cheap
  obtain ⟨C, short, hC, shown⟩ := F.exists_finite_logBounds_wires through along
  refine ⟨card B • C + goods, add_subset (nsmul_subset short) valued, (hC.nsmul _).add finite, ?_⟩
  intro A _ _ large ω jumps moves len surplus
  set L := ∑ b, ℓ b
  let x := ∑ a, (L - len (ω.colour a)) * log 2 + 𝒱.massCoeff * ∑ _ : B, (log 2 + log 2)
  have jumped : (jumps, x, const A C) ∈ wordBounds P A 𝒱 := by
    refine mem_wordBounds_of_forall_mem ?mass fun a => ?projection
    case mass => exact mass_sum_le_exp fun _ => mass_add_le_exp (mass_wire_le ..) (mass_wire_le ..)
    have ends : ω.word p q a ∈ Set.range p ∪ .range q := by
      unfold word
      split_ifs <;> simp
    simpa [jumps, pathEnd] using shown (ω.colour a) _ ends
  let y := card A * ((∑ b, len b - 2 * card B) * log 2)
  have moved : (moves, y, const A goods) ∈ wordBounds P A 𝒱 :=
    sum_push_update_mem_wordBounds enough _
  have both : (card B • jumps + moves, card B • x + y, const A (card B • C + goods)) ∈
      wordBounds P A 𝒱 := (add_mem (nsmul_mem jumped (card B)) moved :)
  refine isAsympRestriction_mono both le_rfl ?_
  calc card B • x + y
    _ = (card B * (card A * (L - 2) + 2 * card B * 𝒱.massCoeff) + surplus) * log 2 := by
        simp [x, y, surplus, ← sum_mul]
        ring
    _ ≤ (card B * (card A * (L - 2) + card A) + surplus) * log 2 := by gcongr
    _ = _ := by ring
theorem Functional.sum_dist_le_sum_sub_one [Nonempty B] :
    ∑ b, F.dist (start b) (stop b) ≤ ∑ b, ℓ b - 1 := by
  classical
  suffices woven : F (card B • ∑ b, wire (𝓞 K) (start b) (stop b)) ≤
      exp (card B * (∑ b, ℓ b - 1) * log 2) by
    simpa [← exp_sum, ← exp_nat_mul, ← sum_mul, log_pos, mul_assoc, Fintype.card_pos] using woven
  obtain ⟨D, bounds, hD, each⟩ := F.exists_finite_jumps_add_moves_mem through along cheap
  refine F.le_exp_of_forall_mem_wordBounds (𝒱 := 𝒱) hD bounds (2 * card B * 𝒱.massCoeff)
    fun A _ large => ?_
  let Ω := Arrangement A B
  have product := sum_mem fun (ω : Ω) (_ : ω ∈ univ) => each A large ω
  simp only [← prod_mk_sum, sum_const] at product
  refine ⟨card Ω, Fintype.card_pos, isAsympRestriction_mono product ?joined (le_of_eq ?balanced)⟩
  case joined =>
    rw [sum_add_distrib, ← smul_sum]
    simpa [smul_comm (card Ω)] using card_nsmul_sum_le_sum_jumps_add_moves p q
      (wire_le_add_wire (𝓞 K)) (fun b => const A (start b)) fun b => const A (stop b)
  case balanced =>
    let len (b) := F.dist (p b) (q b)
    have colours : card B * ∑ ω : Ω, ∑ a, len (ω.colour a) = card Ω * (card A * ∑ b, len b) := by
      simpa using card_nsmul_sum_colour (A := A) len
    simp [← sum_mul, sum_add_distrib, ← mul_sum, len, colours]
    ring
end Weaving
namespace GeodesicFunctional
variable {F : GeodesicFunctional (𝓞 K)}
theorem push_add_mem_adelicLogBounds (q) (hq : q ∈ F.adelicLogBounds 𝒱) (a) :
    (.push (· + a) q.1, q.2) ∈ F.adelicLogBounds 𝒱 :=
  𝒱.push_mem_adelicLogBounds hq fun z hz => by simpa [F.comap_add_const] using hz
theorem wire_mem_adelicLogBounds (v) :
    Functional.lengthBound (𝓞 K) (F.norm v + 𝒱.massCoeff) v ∈ F.adelicLogBounds 𝒱 := by
  rw [Functional.lengthBound, add_mul]
  exact 𝒱.add_massCoeff_mul_mem_adelicLogBounds (by simp [F.dist_eq_norm_sub]) (mass_wire_le ..)
theorem isLong_adelicLogBounds :
    Functional.IsLong (O := 𝓞 K) F.norm (F.adelicLogBounds 𝒱) 2 := by
  intro B _ p v
  wlog nonempty : Nonempty B generalizing B p v
  ·
    obtain ⟨f, hf, -⟩ := this Unit 0 0 inferInstance
    have : IsEmpty B := not_nonempty_iff.1 nonempty
    exact ⟨f, hf, by simp⟩
  by_contra! contra
  let q := p + v
  let U := F.adelicLogBounds 𝒱
  let L := ∑ b, F.dist (p b) (q b) - 2 * card B
  have short (f : Functional (𝓞 K) Plane) (below : U ≤ f.logBounds) :
      ∑ b, f.dist (p b) (q b) < L := by
    simpa [L, q, F.dist_eq_norm_sub, mul_comm] using
      contra f fun c y hy => below (push_add_mem_adelicLogBounds y hy c)
  have bounded (a) : ∃ x, (Tensor.IsAsympRestriction 0 {(a, x)} U) := ⟨_, isAsympRestriction_of_mem
    (𝒱.add_massCoeff_mul_mem_adelicLogBounds (le_exp_log (F a) :) (le_exp_log a.mass))⟩
  have cheap : (Tensor.IsAsympRestriction 0 {(∑ b, wire (𝓞 K) (p b) (q b), L * log 2)} U) := by
    refine rel_of_forall_lt bounded fun f below => ?_
    show f (∑ b, wire (𝓞 K) (p b) (q b)) < exp (L * log 2)
    simpa [← exp_sum, ← sum_mul, log_pos] using short f below
  obtain ⟨η, pos, small⟩ : ∃ η > (0 : ℝ), card B * η < 1 :=
    exists_pos_mul_lt one_pos _
  have far (b) : ∃ s t, ∀ x ∈ Set.range p ∪ .range q,
      F.dist s x + F.dist x (x + v b) + F.dist (x + v b) t ≤ F.dist s t + η := by
    simpa only [F.dist_eq_norm_sub, add_sub_cancel_left] using
      F.norm.exists_nearly_straight_paths (v b) (Set.toFinite _) pos
  choose start stop straight using far
  let ℓ (b) := F.dist (start b) (stop b) + η
  have woven : ∑ b, F.dist (start b) (stop b) ≤ ∑ b, ℓ b - 1 := by
    refine F.sum_dist_le_sum_sub_one (fun b x hx => ?through) (fun b => ?along) cheap
    case through =>
      grw [F.dist_triangle x (x + v b) (stop b), ← add_assoc, straight b x hx]
    case along => exact straight b (p b) (.inl ⟨b, rfl⟩)
  have large : 1 ≤ card B * η := by simpa [ℓ, sum_add_distrib, add_sub_assoc] using woven
  exact small.not_ge large
end GeodesicFunctional
end Tensor
end

-- New.Model.Gaussian.Layout.RateAdditivity
section
open Real Gaussian Layout TopologicalSpace NonemptyCompacts NumberField
open Fintype (card)
namespace Tensor.GeodesicFunctional
variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] (S T : NonemptyCompacts Plane)
variable {S T} in
theorem ghzRateOn_submodular {I} (left : I ≤ S) (right : I ≤ T) :
    F.ghzRateOn (S ⊔ T) + F.ghzRateOn I ≤ F.ghzRateOn S + F.ghzRateOn T := by
  let bit := discreteOn S Bool
  have le := calc exp (F.ghzRateOn (S ⊔ T) * log (card Bool))
    _ ≤ (bit.refineByFibres id T).size F 1 :=
        exp_le_size F fun _ mem _ _ ⟨old, new⟩ => mem.elim old new
    _ ≤ bit.size F 1 * exp ((F.ghzRateOn T - F.ghzRateOn I) * log (card Bool)) :=
        size_refineByFibres_le_mul_exp_sub F (fun _ mem _ _ known => known (left mem)) right
  simpa [bit, size_discreteOn, ← exp_add, ← add_mul, log_pos, ← add_sub_assoc,
    le_sub_iff_add_le] using le
theorem add_ghzRateOn_le_of_concave {Q : NonemptyCompacts Plane}
    (second : ∀ S, F.ghzRateOn (S + Q + Q) + F.ghzRateOn S ≤ 2 * F.ghzRateOn (S + Q)) :
    F.ghzRateOn S + F.ghzRateOn Q ≤ F.ghzRateOn (S + Q) := by
  set V := F.ghzRateOn
  have steps (n : ℕ) (S) : V (S + (n : ℝ) • Q) ≤ V S + n * (V (S + Q) - V S) := by
    induction n generalizing S with
    | zero => simp
    | succ n ih =>
      have split : S + (1 + n : ℝ) • Q ≤ S + Q + (n : ℝ) • Q := by
        grw [add_smul_le, one_smul, add_assoc]
      rw [n.cast_succ, add_comm _ (1 : ℝ)]
      linear_combination F.ghzRateOn_mono split + ih (S + Q) + (n : ℝ) * second S
  obtain ⟨p, hp⟩ := S.nonempty
  have contains (n : ℕ) : n * V Q ≤ V (S + (n : ℝ) • Q) := by
    rw [← F.ghzRateOn_smul Q n.cast_nonneg, ← F.ghzRateOn_singleton_add _ p]
    exact F.ghzRateOn_mono (add_le_add_left (singleton_le_iff.2 hp) _)
  exact le_of_forall_nat_mul_le_add (c := V S) fun n => by linarith [steps n S, contains n]
theorem ghzRateOn_add : F.ghzRateOn (S + T) = F.ghzRateOn S + F.ghzRateOn T := by
  set V := F.ghzRateOn
  induction T using induction_of_isClosed generalizing S with
  | closed =>
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun S => isClosed_eq ?_ ?_
    · exact F.continuous_ghzRateOn.comp (continuous_const.add continuous_id)
    · exact continuous_const.add F.continuous_ghzRateOn
  | point => simp [V, add_comm S]
  | union T hT T' hT' =>
    set Q := T ⊔ T'
    refine (F.ghzRateOn_add_le S Q).antisymm (F.add_ghzRateOn_le_of_concave S fun S => ?_)
    have submodular : V (S + Q + Q) + V (S + T + T') ≤ V (S + Q + T) + V (S + Q + T') := by
      have left : S + T + T' ≤ S + Q + T := by grw [add_right_comm, show T' ≤ Q from le_sup_right]
      have right : S + T + T' ≤ S + Q + T' := by grw [show T ≤ Q from le_sup_left]
      exact add_sup (S + Q) T T' ▸ F.ghzRateOn_submodular left right
    simp only [hT, hT'] at submodular
    linarith
end Tensor.GeodesicFunctional
end

-- New.Model.Geodesic.NormedPlane.Minimal
section
open Filter Topology NumberField
namespace Tensor
variable {K : Type} [Field K] [NumberField K]
namespace Functional
variable (f : Functional (𝓞 K) Plane)
def IsMinimal : Prop := MinimalFor (·.dist = f.dist) (⇑) f
theorem exists_isMinimal : ∃ g : Functional (𝓞 K) Plane, g.dist = f.dist ∧ g.IsMinimal := by
  have closed : IsClosed {g : Functional (𝓞 K) Plane | g.dist = f.dist} :=
    isClosed_eq (continuous_pi fun p => continuous_pi fun q => continuous_dist p q) continuous_const
  have compact := isCompact_of_dist_le closed 0 fun p => ⟨_, fun _ eq => (congrFun₂ eq 0 p).le⟩
  obtain ⟨_, -, ⟨g, same : g.dist = f.dist, rfl⟩, minimal⟩ :=
    (compact.image continuous_induced_dom).exists_le_minimal ⟨f, rfl, rfl⟩
  exact ⟨g, same, rfl, fun h eq => minimal ⟨h, eq.trans same, rfl⟩⟩
end Functional
theorem GeodesicFunctional.rpow_le_comap_smul (F : GeodesicFunctional (𝓞 K)) {V} (y : V → Plane) (a)
    {t : ℝ} (ht : 1 ≤ t) : F.comap y a ^ t ≤ F.comap (t • y) a := by
  have pos : 0 < t := by linarith
  have rest : 0 ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht)
  have free : F.comap 0 a ≤ 1 := F.le_one_of_rel (a.push_const_isAsympRestriction_scalar_one 0)
  rw [← Real.le_rpow_inv_iff_of_pos (by bound) (by bound) pos]
  calc _ ≤ F.comap 0 a ^ (1 - t⁻¹) * F.comap (t • y) a ^ t⁻¹ := by
        simpa [pos.ne'] using F.comap_le_rpow_mul_rpow a 0 (t • y) rest (inv_pos.2 pos).le (by simp)
    _ ≤ _ := mul_le_of_le_one_left (by bound) (Real.rpow_le_one (by bound) free rest)
theorem Functional.IsMinimal.isHomogeneous {F : GeodesicFunctional (𝓞 K)} (minimal : F.IsMinimal) :
    F.IsHomogeneous := by
  refine ⟨fun y a (t : ℝ) pos => ?_⟩
  wlog large : 1 ≤ t generalizing y t
  · have back : F.comap y a = F.comap (t • y) a ^ t⁻¹ := by
      simpa [pos.ne'] using this (t • y) _ (inv_pos.2 pos) ((one_le_inv₀ pos).2 (by linarith))
    rw [back, Real.rpow_inv_rpow (nonneg ..) pos.ne']
  let g := F.magnify 0 (inv_pos.2 pos)
  have same : g.dist = F.dist := funext₂ fun p q => by
    simp [g, F.dist_eq_norm_sub, ← smul_sub, map_smul_eq_mul, abs_of_pos pos, pos.ne']
  have below : ⇑g ≤ F.toFunctional := fun b => by
    simpa [g, Pi.smul_def, pos.ne'] using F.rpow_le_comap_smul (t⁻¹ • ·) b large
  have eq : ⇑F.toFunctional = g := (minimal.le_of_le same below).antisymm below
  simpa [g, Function.comp_def, pos.ne'] using congrFun eq (a.push (t • y))
theorem HasNonTreeFunctional.exists_isCurved_isMinimal (h : HasNonTreeFunctional K) :
    ∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsMinimal := by
  obtain ⟨G⟩ := h.nonempty_geodesicFunctional
  obtain ⟨e, u, κ, independent, unit, expansion⟩ := G.norm.exists_tendsto_mul_sub G.norm_pos
  have pos : 0 < κ := G.curvature_pos (independent.ne_zero 0) unit expansion
  let A : Plane →ₗ[ℝ] Plane :=
    .coprod (.toSpanSingleton _ _ ((√κ)⁻¹ • e)) (.toSpanSingleton _ _ u)
  have axes (p : Plane) : A p = ((√κ)⁻¹ * p.1) • e + p.2 • u := by simp [A, smul_smul, mul_comm]
  have injective (p) (zero : A p = 0) : p = 0 := by
    simpa [Prod.ext_iff, pos.le, pos.ne'] using
      independent.eq_zero_of_pair ((axes p).symm.trans zero)
  obtain ⟨g, same, minimal⟩ := (G.comap A).exists_isMinimal
  let F : GeodesicFunctional (𝓞 K) :=
    { toFunctional := g
      norm := G.norm.comp A
      norm_pos p ne := G.norm_pos _ (mt (injective p) ne)
      dist_eq_norm_sub := by simp [same, G.dist_eq_norm_sub] }
  have square (x) : κ * ((√κ)⁻¹ * x) ^ 2 = x ^ 2 := by simp [mul_pow, pos.le, pos.ne']
  refine ⟨F, ⟨by simpa [F, axes], fun x => ?_⟩, minimal⟩
  simpa only [F, Seminorm.comp_apply, axes, square] using expansion ((√κ)⁻¹ * x)
end Tensor
end
