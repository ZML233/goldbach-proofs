import Mathlib
import Conjectures.Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex.FactorSimplexCount
import Conjectures.Goldbach.RoughLabelledFullPrefix.DyadicContraction

open Finset Filter MeasureTheory Real
open scoped Classical Topology

noncomputable section
namespace RoughLabelledFullPrefix

section FixedParams
variable {k s : ℕ} {a : ℝ} {B : Fin s → Fin (k + 1) → ℝ} {c : Fin s → ℝ}

def polyPred (a : ℝ) (B : Fin s → Fin (k + 1) → ℝ) (c : Fin s → ℝ)
    (x : Fin (k + 1) → ℝ) : Prop :=
  (∀ i, a ≤ x i) ∧ ∀ j, (∑ i, B j i * x i) ≤ c j

def massIntegrand (a : ℝ) (B : Fin s → Fin (k + 1) → ℝ) (c : Fin s → ℝ)
    (y : Fin k → ℝ) : ℝ :=
  let x := PrimeSimplex.lift y
  if ∀ i, 0 < x i then
    (if polyPred a B c x then (1 : ℝ) else 0) / (((k + 1).factorial : ℝ) * ∏ i, x i)
  else 0

def fullPrefixSet (a : ℝ) (B : Fin s → Fin (k + 1) → ℝ) (c : Fin s → ℝ) (N : ℕ) :
    Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 N)).filter (fun q =>
    let n := ∏ i, q i
    (∀ i, (q i).Prime) ∧ n ≤ N ∧
      polyPred a B c (fun i => Real.log (q i : ℝ) / Real.log (n : ℝ)))

lemma massIntegrand_eq_indicator (ha : 0 < a) :
    massIntegrand a B c =
      (PrimeSimplex.region (PrimeSimplex.S a B c)).indicator
        (fun w => (∏ i : Fin (k + 1), PrimeSimplex.lift w i)⁻¹ / ((k + 1).factorial : ℝ)) := by
  funext y
  dsimp only [massIntegrand]
  by_cases hy : y ∈ PrimeSimplex.region (PrimeSimplex.S a B c)
  · rw [Set.indicator_of_mem hy]
    have hS : PrimeSimplex.S a B c (PrimeSimplex.lift y) := hy
    have hpos : ∀ i, 0 < PrimeSimplex.lift y i := fun i => ha.trans_le (hS.1 i)
    have hP : polyPred a B c (PrimeSimplex.lift y) := ⟨hS.1, hS.2.2⟩
    rw [ite_eq_left hpos, ite_eq_left hP]
    ring
  · rw [Set.indicator_of_notMem hy]
    have hnotP : ¬ polyPred a B c (PrimeSimplex.lift y) := by
      intro hP
      exact hy ⟨hP.1, PrimeSimplex.lift_sum y, hP.2⟩
    rw [ite_eq_right hnotP, zero_div, ite_self]

lemma integrable_massIntegrand (ha : 0 < a) :
    MeasureTheory.Integrable (massIntegrand a B c) := by
  rw [massIntegrand_eq_indicator ha]
  have hm : MeasurableSet (PrimeSimplex.region (PrimeSimplex.S a B c)) :=
    (PrimeSimplex.region_closed (δ := a) (A := B) (c := c)).measurableSet
  have hf : volume (PrimeSimplex.region (PrimeSimplex.S a B c)) ≠ ⊤ :=
    (PrimeSimplex.small_volume (A := B) (c := c) ha).ne
  have hg : Measurable (fun w : Fin k → ℝ => (∏ i : Fin (k + 1), PrimeSimplex.lift w i)⁻¹) :=
    (continuous_finsetProd _ (fun i _ => PrimeSimplex.lift_cont i)).measurable.inv
  have hi_on : IntegrableOn (fun w : Fin k → ℝ => (∏ i : Fin (k + 1), PrimeSimplex.lift w i)⁻¹)
      (PrimeSimplex.region (PrimeSimplex.S a B c)) := by
    refine (integrableOn_const (C := (a ^ (k + 1))⁻¹) hf).mono' hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hm] with w hw
    obtain ⟨h1, _⟩ := PrimeSimplex.density_bounds ha hw
    rwa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h1)]
  exact IntegrableOn.integrable_indicator (hi_on.div_const ((k + 1).factorial : ℝ)) hm

lemma integral_massIntegrand (ha : 0 < a) :
    (∫ y, massIntegrand a B c y) = PrimeSimplex.mass (PrimeSimplex.S a B c) := by
  have hm : MeasurableSet (PrimeSimplex.region (PrimeSimplex.S a B c)) :=
    (PrimeSimplex.region_closed (δ := a) (A := B) (c := c)).measurableSet
  rw [massIntegrand_eq_indicator ha, MeasureTheory.integral_indicator hm,
    MeasureTheory.integral_div]
  rfl

lemma coords_sum_eq_one {q : Fin (k + 1) → ℕ} (hq : ∀ i, (q i).Prime) :
    (∑ i : Fin (k + 1), PrimeSimplex.coords q (PrimeSimplex.num q) i) = 1 := by
  have hnum_gt1 : 1 < PrimeSimplex.num q := by
    have hpos : 0 < ∏ i, q i := Finset.prod_pos fun i _ => (hq i).pos
    have hdvd : q 0 ∣ ∏ i, q i := Finset.dvd_prod_of_mem q (Finset.mem_univ 0)
    exact (hq 0).one_lt.trans_le (Nat.le_of_dvd hpos hdvd)
  have hlog_pos : 0 < Real.log (PrimeSimplex.num q : ℝ) :=
    Real.log_pos (by exact_mod_cast hnum_gt1)
  unfold PrimeSimplex.coords PrimeSimplex.num
  rw [← Finset.sum_div, ← Real.log_prod (fun i _ => by exact_mod_cast (hq i).ne_zero),
    ← Nat.cast_prod]
  exact div_self hlog_pos.ne'

lemma mem_fullPrefixSet_iff {N : ℕ} {q : Fin (k + 1) → ℕ} :
    q ∈ fullPrefixSet a B c N ↔
      PrimeSimplex.primes q ∧ PrimeSimplex.num q ≤ N ∧
        PrimeSimplex.S a B c (PrimeSimplex.coords q (PrimeSimplex.num q)) := by
  rw [fullPrefixSet, Finset.mem_filter]
  constructor
  · rintro ⟨_, hpr, hle, hP⟩
    refine ⟨hpr, hle, hP.1, coords_sum_eq_one hpr, hP.2⟩
  · rintro ⟨hpr, hle, hS⟩
    refine ⟨?_, hpr, hle, hS.1, hS.2.2⟩
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨(hpr i).one_le, ?_⟩
    have hpos : 0 < PrimeSimplex.num q := PrimeSimplex.num_pos hpr
    have hdvd : q i ∣ PrimeSimplex.num q :=
      Finset.dvd_prod_of_mem q (Finset.mem_univ i)
    exact (Nat.le_of_dvd hpos hdvd).trans hle

lemma fullPrefixSet_half_subset (N : ℕ) :
    fullPrefixSet a B c (N / 2) ⊆ fullPrefixSet a B c N := by
  intro q hq
  rw [mem_fullPrefixSet_iff] at hq ⊢
  exact ⟨hq.1, hq.2.1.trans (Nat.div_le_self N 2), hq.2.2⟩

lemma fullPrefixSet_sdiff_eq_ordered (N : ℕ) :
    fullPrefixSet a B c N \ fullPrefixSet a B c (N / 2) =
      PrimeSimplex.ordered (PrimeSimplex.S a B c) N := by
  ext q
  rw [Finset.mem_sdiff, mem_fullPrefixSet_iff, mem_fullPrefixSet_iff, PrimeSimplex.mem_ordered,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hpr, hle, hS⟩, hnot⟩
    have hgt : N / 2 < PrimeSimplex.num q := by
      by_contra hng
      exact hnot ⟨hpr, Nat.le_of_not_lt hng, hS⟩
    exact ⟨hpr, ⟨hgt, hle⟩, hS⟩
  · rintro ⟨hpr, ⟨hgt, hle⟩, hS⟩
    exact ⟨⟨hpr, hle, hS⟩, fun h => (Nat.not_le_of_gt hgt) h.2.1⟩

lemma card_fullPrefixSet_sub (N : ℕ) :
    ((fullPrefixSet a B c N).card : ℝ) - ((fullPrefixSet a B c (N / 2)).card : ℝ) =
      ((PrimeSimplex.ordered (PrimeSimplex.S a B c) N).card : ℝ) := by
  have hsub := fullPrefixSet_half_subset (a := a) (B := B) (c := c) N
  rw [← fullPrefixSet_sdiff_eq_ordered N, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]

theorem fullPrefix_convergence (ha : 0 < a) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      |Real.log (N : ℝ) / (N : ℝ) * ((fullPrefixSet a B c N).card : ℝ) /
        ((k + 1).factorial : ℝ) - PrimeSimplex.mass (PrimeSimplex.S a B c)| ≤ ε := by
  let S₀ := PrimeSimplex.S a B c
  let μ : ℝ := PrimeSimplex.mass S₀
  let F : ℕ → ℝ := fun N =>
    Real.log (N : ℝ) / (N : ℝ) * ((fullPrefixSet a B c N).card : ℝ) / ((k + 1).factorial : ℝ)
  let Δ : ℕ → ℝ := fun N =>
    Real.log (N : ℝ) / (N : ℝ) *
      (((fullPrefixSet a B c N).card : ℝ) - ((fullPrefixSet a B c (N / 2)).card : ℝ)) /
      ((k + 1).factorial : ℝ)
  let α : ℕ → ℝ := fun N =>
    (((N / 2 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log ((N / 2 : ℕ) : ℝ))
  let e : ℕ → ℝ := fun N => F N - μ
  let r : ℕ → ℝ := fun N => Δ N + (α N - 1) * μ
  have hΔ_lim : Tendsto Δ atTop (𝓝 ((1 / 2 : ℝ) * μ)) := by
    have hord := (PrimeSimplex.ordered_limit (A := B) (c := c) ha).const_mul (1 / 2 : ℝ)
    refine hord.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    dsimp only [Δ, S₀, PrimeSimplex.score, PrimeSimplex.Z]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_fullPrefixSet_sub]
    field_simp
  have hα_lim : Tendsto α atTop (𝓝 (1 / 2 : ℝ)) := tendsto_half_scale
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have h := hΔ_lim.add ((hα_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const μ)
    have hzero : (1 / 2 : ℝ) * μ + ((1 / 2 : ℝ) - 1) * μ = 0 := by ring
    rwa [hzero] at h
  have hrec : ∀ N : ℕ, 4 ≤ N → e N = α N * e (N / 2) + r N := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hhalf_pos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N / 2)
    have hlog_half : 0 < Real.log ((N / 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N / 2))
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    have hαF : α N * F (N / 2) =
        Real.log (N : ℝ) / (N : ℝ) * ((fullPrefixSet a B c (N / 2)).card : ℝ) /
          ((k + 1).factorial : ℝ) := by
      dsimp only [α, F]
      field_simp
    have hF_split : F N = Δ N + α N * F (N / 2) := by
      rw [hαF]
      dsimp only [F, Δ]
      ring
    dsimp only [e, r]
    linarith [hF_split]
  exact tendsto_zero_of_dyadic_rec hrec hα_lim hr_lim

end FixedParams

end RoughLabelledFullPrefix
end

theorem Conjectures.Goldbach.RoughLabelledFullPrefix : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    ∀ k : ℕ, 1 ≤ k → ∀ a : ℝ, 0 < a →
    ∀ (s : ℕ) (B : Fin s → Fin (k+1) → ℝ) (c : Fin s → ℝ),
      let P := fun x : Fin (k+1) → ℝ => (∀ i, a ≤ x i) ∧ ∀ j, (∑ i, B j i * x i) ≤ c j
      let I := mass k 1 (fun x => if P x then 1 else 0)
      let T := fun N : ℕ =>
        (Fintype.piFinset (fun _ : Fin (k+1) => Finset.Icc 1 N)).filter (fun q =>
          let n := ∏ i, q i
          (∀ i, (q i).Prime) ∧ n ≤ N ∧ P (fun i => Real.log (q i) / Real.log n))
      MeasureTheory.Integrable I ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
        |Real.log N / N * ((T N).card:ℝ) / (k+1).factorial - (∫ y, I y)| ≤ ε) := by
  classical
  intro lift₀ mass₀ k _hk a ha s B c P I T
  have hI_eq : I = RoughLabelledFullPrefix.massIntegrand a B c := by
    funext y
    dsimp only [I, mass₀, lift₀, PrimeSimplex.lift, RoughLabelledFullPrefix.massIntegrand,
      P, RoughLabelledFullPrefix.polyPred]
    by_cases hpos : ∀ i : Fin (k + 1), 0 < (if h : i.val < k then y ⟨i.val, h⟩ else 1 - ∑ j, y j)
    · by_cases hP :
        (∀ i : Fin (k + 1), a ≤ (if h : i.val < k then y ⟨i.val, h⟩ else 1 - ∑ j, y j)) ∧
          ∀ j : Fin s, (∑ i, B j i * (if h : i.val < k then y ⟨i.val, h⟩ else 1 - ∑ j, y j)) ≤ c j
      · simp [hpos, hP]
      · simp [hpos]
    · simp [hpos]
  have hT_eq : ∀ N : ℕ, T N = RoughLabelledFullPrefix.fullPrefixSet a B c N := by
    intro N
    ext q
    simp only [T, RoughLabelledFullPrefix.fullPrefixSet, Finset.mem_filter, P,
      RoughLabelledFullPrefix.polyPred]
  rw [hI_eq]
  refine ⟨RoughLabelledFullPrefix.integrable_massIntegrand ha, ?_⟩
  rw [RoughLabelledFullPrefix.integral_massIntegrand ha]
  intro ε hε
  obtain ⟨M, hM⟩ :=
    RoughLabelledFullPrefix.fullPrefix_convergence (B := B) (c := c) ha ε hε
  refine ⟨M, fun N hN => ?_⟩
  rw [hT_eq N]
  exact hM N hN
