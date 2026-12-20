import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation
import Conjectures.LonelyRunner.TernaryResidueShift
import Conjectures.LonelyRunner.ThreeChoiceShift
import Conjectures.LonelyRunner.WeightedRatioForestSafeShift

open MeasureTheory Set Finset
open scoped ENNReal

/- The core estimate uses the periodic splitting identity of
   PeriodicTimeSplittingAndSpeedDilation. The ratio bound uses
   WeightedRatioForestSafeShift, including its closed bad-arc count.
   The greedy shift uses TernaryResidueShift and ThreeChoiceShift. -/
namespace RunnerPrimeRatioCollision

noncomputable section

private abbrev gap := RunnerThree.gap

private theorem gap_add_int (x : ℝ) (k : ℤ) : gap (x + k) = gap x := by
  simp only [RunnerThree.gap, Int.fract_add_intCast]

private theorem gap_add_nat (x : ℝ) (k : ℕ) : gap (x + k) = gap x := by
  simpa only [Int.cast_natCast] using gap_add_int x (k : ℤ)

private abbrev PeriodicSplit (μ : Measure ℝ) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ E : Set ℝ, MeasurableSet E →
    (∀ t : ℝ, t + 1 ∈ E ↔ t ∈ E) → ∀ z : ℝ,
    μ.real (Set.Ioo 0 1 ∩ E) =
      (∑ j ∈ Finset.range d, μ.real {t ∈ Set.Ico z (z + 1) | (t + j) / (d : ℝ) ∈ E}) / (d : ℝ)

private theorem runner_measure (μ : Measure ℝ) (hperiodic : PeriodicSplit μ)
    (hIcc : ∀ a b : ℝ, a ≤ b → μ.real (Set.Icc a b) = b - a)
    (hIco : ∀ a b : ℝ, a ≤ b → μ.real (Set.Ico a b) = b - a)
    (hfinite : μ (Set.Icc 0 1) ≠ ∞) (v : ℕ) (hv : 0 < v) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    μ.real {t : ℝ | t ∈ Set.Ioo 0 1 ∧ gap ((v : ℝ) * t) ≤ δ} ≤ 2 * δ := by
  let E : Set ℝ := {t | gap ((v : ℝ) * t) ≤ δ}
  let A : Set ℝ := {t | t ∈ Set.Ico (0 : ℝ) 1 ∧ gap t ≤ δ}
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hm : Measurable (fun t : ℝ => gap ((v : ℝ) * t)) := by
    unfold gap RunnerThree.gap
    have hf := Measurable.comp (measurable_fract : Measurable (Int.fract : ℝ → ℝ)) (measurable_const.mul measurable_id :
      Measurable (fun t : ℝ => (v : ℝ) * t))
    exact hf.min (measurable_const.sub hf)
  have hE : MeasurableSet E := measurableSet_le hm measurable_const
  have hperiod (t : ℝ) : t + 1 ∈ E ↔ t ∈ E := by
    change gap ((v : ℝ) * (t + 1)) ≤ δ ↔ gap ((v : ℝ) * t) ≤ δ
    rw [mul_add, mul_one, gap_add_nat]
  have hsplit := hperiodic v hv E hE hperiod 0
  have hset (j : ℕ) :
      {t : ℝ | t ∈ Set.Ico 0 (0 + 1) ∧ (t + j) / (v : ℝ) ∈ E} = A := by
    ext t
    change (t ∈ Set.Ico 0 (0 + 1) ∧ gap ((v : ℝ) * ((t + j) / (v : ℝ))) ≤ δ) ↔
      (t ∈ Set.Ico 0 1 ∧ gap t ≤ δ)
    rw [zero_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hvR.ne', gap_add_nat]
  change μ.real (Set.Ioo 0 1 ∩ E) ≤ 2 * δ
  rw [hsplit]
  simp only [hset, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hvR.ne']
  have ha : A ⊆ Set.Icc 0 δ ∪ Set.Ico (1 - δ) 1 := by
    rintro t ⟨ht, hg⟩
    have hf : Int.fract t = t := Int.fract_eq_self.mpr ht
    change min (Int.fract t) (1 - Int.fract t) ≤ δ at hg
    rw [hf, min_le_iff] at hg
    rcases hg with hl | hr
    · exact Or.inl ⟨ht.1, hl⟩
    · exact Or.inr ⟨by linarith, ht.2⟩
  have hfin : μ (Set.Icc (0 : ℝ) δ ∪ Set.Ico (1 - δ) 1) ≠ ∞ :=
    ne_top_of_le_ne_top hfinite (measure_mono (fun t ht => by
      rcases ht with hl | hr
      · exact ⟨hl.1, hl.2.trans hδ'⟩
      · exact ⟨by linarith [hr.1], hr.2.le⟩) :
      μ (Set.Icc (0 : ℝ) δ ∪ Set.Ico (1 - δ) 1) ≤ μ (Set.Icc 0 1))
  calc
    μ.real A ≤ μ.real (Set.Icc 0 δ ∪ Set.Ico (1 - δ) 1) := measureReal_mono ha hfin
    _ ≤ μ.real (Set.Icc 0 δ) + μ.real (Set.Ico (1 - δ) 1) := measureReal_union_le _ _
    _ = 2 * δ := by
      rw [hIcc _ _ hδ, hIco (1 - δ) 1 (by linarith)]
      ring

private theorem core_measure (μ : Measure ℝ) (hperiodic : PeriodicSplit μ)
    (hIcc : ∀ a b : ℝ, a ≤ b → μ.real (Set.Icc a b) = b - a)
    (hIco : ∀ a b : ℝ, a ≤ b → μ.real (Set.Ico a b) = b - a)
    (hIoo : μ.real (Set.Ioo 0 1) = 1) (hfinite : μ (Set.Icc 0 1) ≠ ∞)
    {c : ℕ} (u : Fin c → ℕ) (hu : ∀ i, 0 < u i)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    1 - (c : ℝ) * (2 * δ) ≤
      μ.real {s : ℝ | s ∈ Set.Ioo 0 1 ∧ ∀ i, δ < gap ((u i : ℝ) * s)} := by
  let I := Set.Ioo (0 : ℝ) 1
  let B (i : Fin c) := {s ∈ I | gap ((u i : ℝ) * s) ≤ δ}
  let U := ⋃ i, B i
  have hsub : U ⊆ I := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact hi.1
  have hmeas : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro i
    have hf := Measurable.comp (measurable_fract : Measurable (Int.fract : ℝ → ℝ)) (measurable_const.mul measurable_id :
      Measurable (fun t : ℝ => (u i : ℝ) * t))
    exact measurableSet_Ioo.inter (measurableSet_le (hf.min (measurable_const.sub hf)) measurable_const)
  have hU : μ.real U ≤ (c : ℝ) * (2 * δ) :=
    calc
      μ.real U ≤ ∑ i, μ.real (B i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin c, 2 * δ := Finset.sum_le_sum fun i _ => runner_measure μ hperiodic hIcc hIco hfinite _ (hu i) _ hδ hδ'
      _ = _ := by simp
  have heq : {s : ℝ | s ∈ Set.Ioo 0 1 ∧ ∀ i, δ < gap ((u i : ℝ) * s)} = I \ U := by
    ext s
    constructor
    · intro h
      exact ⟨h.1, fun hU => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
        exact (not_le_of_gt (h.2 i)) hi.2⟩
    · intro h
      exact ⟨h.1, fun i => lt_of_not_ge fun hi =>
        h.2 (Set.mem_iUnion.mpr ⟨i, h.1, hi⟩)⟩
  have hI : μ I ≠ ∞ := ne_top_of_le_ne_top hfinite (measure_mono Ioo_subset_Icc_self)
  rw [heq, measureReal_sdiff hsub hmeas hI, hIoo]
  linarith

private theorem shifts_core {p c : ℕ} (hp : 0 < p) (u : Fin c → ℕ) (s : ℝ) (x : ℕ)
    (i : Fin c) :
    gap (((p * u i : ℕ) : ℝ) * ((s + x) / (p : ℝ))) = gap ((u i : ℝ) * s) := by
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have heq : (((p * u i : ℕ) : ℝ) * ((s + x) / (p : ℝ))) =
      (u i : ℝ) * s + ((u i * x : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [heq, gap_add_nat]

private def foldedResidue (M w : ℕ) := min (w % M) (M - w % M)

private theorem fold_gap {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k x w : ℕ) :
    gap ((w : ℝ) * (((k : ℝ) / q + x) / p)) =
      gap ((foldedResidue (q * p) w : ℝ) * (((k : ℝ) / q + x) / p)) := by
  let M := q * p
  let T : ℝ := ((k : ℝ) / q + x) / p
  let r := w % M
  let l := w / M
  let z := k + q * x
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hM : (M : ℝ) * T = (z : ℝ) := by
    dsimp [M, T, z]
    push_cast
    field_simp
  have hw : r + M * l = w := Nat.mod_add_div w M
  have hr : r ≤ M := (Nat.mod_lt w (show 0 < M from Nat.mul_pos hq hp)).le
  have heq : (w : ℝ) * T = (r : ℝ) * T + ((l * z : ℕ) : ℝ) := by
    have hwR : (r : ℝ) + (M : ℝ) * l = (w : ℝ) := by exact_mod_cast hw
    push_cast
    rw [← hwR]
    calc
      ((r : ℝ) + (M : ℝ) * l) * T = (r : ℝ) * T + (l : ℝ) * ((M : ℝ) * T) := by ring
      _ = _ := by rw [hM]
  change gap ((w : ℝ) * T) = gap ((foldedResidue M w : ℝ) * T)
  rw [heq, gap_add_nat]
  change gap ((r : ℝ) * T) = gap (((min r (M - r) : ℕ) : ℝ) * T)
  by_cases h : r ≤ M - r
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : M - r ≤ r), Nat.cast_sub hr]
    have heq' : ((M : ℝ) - r) * T = -((r : ℝ) * T) + (z : ℝ) := by
      rw [← hM]
      ring
    rw [heq', gap_add_nat]
    exact (RunnerThree.gap_neg _).symm

private theorem class_budget {N p d : ℕ} (hp : N ^ 2 < p) (hd : 2 * d < N) :
    d * (2 * p / N + 1) < p := by
  have hdiv := Nat.div_mul_le_self (2 * p) N
  have hprod : d * N ≤ N ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right N (by omega)
  have hstrict : 2 * d * p + d * N < N * p := by
    calc
      2 * d * p + d * N < 2 * d * p + p := Nat.add_lt_add_left (hprod.trans_lt hp) _
      _ = (2 * d + 1) * p := by ring
      _ ≤ N * p := Nat.mul_le_mul_right p (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a := N)
  calc
    d * (2 * p / N + 1) * N = d * ((2 * p / N) * N) + d * N := by ring
    _ ≤ d * (2 * p) + d * N := Nat.add_le_add_right (Nat.mul_le_mul_left _ hdiv) _
    _ = 2 * d * p + d * N := by ring
    _ < N * p := hstrict
    _ = p * N := Nat.mul_comm _ _

/- The next two estimates are adapted from WeightedRatioForestSafeShift.
   The source uses the same single-runner bound for the ratio forest. -/
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
private theorem near (x r : K) :
    min (Int.fract x) (1 - Int.fract x) ≤ r ↔
      ∃ z : ℤ, |x - z| ≤ r := by
  constructor
  · intro h
    rcases min_le_iff.mp h with h | h
    · exact ⟨⌊x⌋, by rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]; exact h⟩
    · refine ⟨⌊x⌋+1, ?_⟩
      rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one x))]
      unfold Int.fract at h
      linarith
  · rintro ⟨z, hz⟩
    rcases abs_le.mp hz with ⟨h₁,h₂⟩
    rcases le_or_gt z ⌊x⌋ with h|h
    · apply min_le_of_left_le
      have h' : (z : K) ≤ ⌊x⌋ := by exact_mod_cast h
      unfold Int.fract
      linarith
    · apply min_le_of_right_le
      have h' : (⌊x⌋ : K) + 1 ≤ z := by exact_mod_cast (show ⌊x⌋ + 1 ≤ z by omega)
      unfold Int.fract
      linarith

private theorem badCap {N p v : ℕ} (hn : 0 < N) (hp : p.Prime) (hv : ¬ p ∣ v)
    (s : K) (B : Finset (Fin p))
    (h : ∀ x ∈ B, ∃ z : ℤ, |(v:K)*((x.val:K)+s)/p-z| ≤ 1/(N:K)) :
    B.card ≤ 2*p/N+1 := by
  classical
  let b := -(p:K)/N - (v:K)*s
  let J : ℤ := ⌈b⌉
  have pn : 0 < (N : K) := by positivity
  have pp : 0 < (p : K) := by exact_mod_cast hp.pos
  have hx : ∀ x : Fin p, ∃ z : ℤ, x ∈ B →
      |(v:K)*((x.val:K)+s)/p-z| ≤ 1/(N:K) := by
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨z,hz⟩ := h x hx
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => (hx h').elim⟩
  choose z hz using hx
  let k := fun x : Fin p => (v:ℤ)*x.val - (p:ℤ)*z x
  have bounds (x : Fin p) (hx : x ∈ B) :
      J ≤ k x ∧ ((k x:K)-J) ≤ 2*p/(N:K) := by
    have h₁ := (abs_le.mp (hz x hx))
    have h₂ := (le_div_iff₀ pp).mp (show -(1/(N:K)) + z x ≤ (v:K)*((x.val:K)+s)/p by linarith)
    have h₃ := (div_le_iff₀ pp).mp (show (v:K)*((x.val:K)+s)/p ≤ 1/(N:K) + z x by linarith)
    have eq : (1/(N:K)) * p = (p:K)/N := by ring
    have lower : b ≤ (k x:K) := by
      dsimp [k,b]
      push_cast
      rw [add_mul, neg_mul, eq] at h₂
      rw [neg_div]
      linarith
    refine ⟨Int.ceil_le.mpr lower, ?_⟩
    have hj : b ≤ (J:K) := Int.le_ceil _
    dsimp [b] at hj
    rw [neg_div] at hj
    rw [add_mul, eq] at h₃
    dsimp [k]
    push_cast
    rw [mul_div_assoc]
    linarith
  rw [← Finset.card_range (2*p/N+1)]
  apply Finset.card_le_card_of_injOn (fun x => (k x-J).toNat)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := bounds x hx
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hn).mpr
    have hu : (((k x-J).toNat:ℕ):K) = (k x:K)-J := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h₁), Int.cast_sub]
    rw [← hu] at h₂
    exact_mod_cast (le_div_iff₀ pn).mp h₂
  · intro x hx y hy he
    have h₁ := (bounds x hx).1
    have h₂ := (bounds y hy).1
    change (k x-J).toNat = (k y-J).toNat at he
    have eq : k x = k y := by omega
    have hm : v*x.val ≡ v*y.val [MOD p] := by
      apply Int.natCast_modEq_iff.mp
      rw [Int.modEq_iff_dvd]
      push_cast
      refine ⟨z y-z x, ?_⟩
      dsimp [k] at eq
      linear_combination -eq
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime
      (hp.coprime_iff_not_dvd.mpr hv).gcd_eq_one hm).eq_of_lt_of_lt x.isLt y.isLt)


end

end RunnerPrimeRatioCollision

open RunnerPrimeRatioCollision in
theorem Conjectures.LonelyRunner.PrimeBlockRatioForestAndRationalCollision : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∀ (N p : ℕ) (hp : p.Prime), 20 ≤ N → N ^ 2 < p →
    haveI : Fact p.Prime := ⟨hp⟩
    let c := 2 * N / 5
    let m := N - 1 - c
    ∀ (u : Fin c → ℕ) (w : Fin m → ℕ), (∀ i, 0 < u i) → (∀ j, 0 < w j ∧ ¬ p ∣ w j) →
    ((1 : ℝ) / 5 ≤ 1 - 2 * (c : ℝ) / (N : ℝ) ∧
      1 - 2 * (c : ℝ) / (N : ℝ) ≤ MeasureTheory.volume.real
        {s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i : Fin c, 1 / (N : ℝ) < ρ ((u i : ℝ) * s)}) ∧
    (StrictMono w → ∀ (E : Finset (Fin m)) (parent : Fin m → Fin m),
      (∀ i ∈ E, parent i < i) →
      m * (2 * p / N + 1) < p + ∑ i ∈ E, 2 * p / (N * (w i / Nat.gcd (w i) (w (parent i)))) →
      ∃ t : ℝ, 0 < t ∧
        (∀ i, 1 / (N : ℝ) < ρ (((p * u i : ℕ) : ℝ) * t)) ∧
        (∀ j, 1 / (N : ℝ) < ρ ((w j : ℝ) * t))) ∧
    (∀ q k : ℕ, 2 ≤ q → 0 < k → k < q →
      (∀ i, 1 / (N : ℝ) ≤ ρ ((u i : ℝ) * (k : ℝ) / (q : ℝ))) →
      2 * (Finset.univ.image (fun j : Fin m =>
        min (w j % (q * p)) (q * p - w j % (q * p)))).card < N →
      ∃ x : Fin p,
        let t : ℝ := ((k : ℝ) / (q : ℝ) + (x.val : ℝ)) / (p : ℝ)
        0 < t ∧
        (∀ i, 1 / (N : ℝ) ≤ ρ (((p * u i : ℕ) : ℝ) * t)) ∧
        (∀ j, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t))) ∧
    (∀ (a : ℤ) (π : Equiv.Perm (Fin m)) (σ : Fin m → ℤ),
      (∀ i, σ i = -1 ∨ σ i = 1) →
      (∀ i : Fin m, ρ ((a : ℝ) * (w (π i) : ℝ) / (p : ℝ) -
        (σ i : ℝ) / (3 : ℝ) ^ (m - i.val)) ≤ 1 / (6 * (3 : ℝ) ^ (m - i.val))) →
      ∃ t : ℝ, 0 < t ∧
        (∀ i, 1 / (N : ℝ) ≤ ρ (((p * u i : ℕ) : ℝ) * t)) ∧
        (∀ j, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t))) ∧
    ((∀ θ : Fin m → ℝ, ∃ x : ZMod p, ∀ j : Fin m,
        1 / (N : ℝ) ≤ ρ (θ j + ((x * (w j : ZMod p)).val : ℝ) / (p : ℝ))) →
      ∃ t : ℝ, 0 < t ∧
        (∀ i, 1 / (N : ℝ) ≤ ρ (((p * u i : ℕ) : ℝ) * t)) ∧
        (∀ j, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)))) := by
  classical
  intro ρ N p hp hN hpN c m u w hu hw
  have : Fact p.Prime := ⟨hp⟩
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hm : 1 ≤ m := by dsimp [m, c]; omega
  have hN20 : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hδ12 : (1 : ℝ) / N ≤ 1 / 12 := by
    apply (div_le_div_iff₀ hNR (by norm_num)).mpr
    linarith
  let S : Set ℝ := {s | s ∈ Ioo (0 : ℝ) 1 ∧
    ∀ i, 1 / (N : ℝ) < gap ((u i : ℝ) * s)}
  have hcore : 1 - 2 * (c : ℝ) / (N : ℝ) ≤ volume.real S := by
    rw [show 1 - 2 * (c : ℝ) / (N : ℝ) = 1 - (c : ℝ) * (2 * (1 / (N : ℝ))) by ring]
    exact core_measure volume
      Conjectures.LonelyRunner.PeriodicTimeSplittingAndSpeedDilation.1
      (fun _ _ h => Real.volume_real_Icc_of_le h)
      (fun _ _ h => Real.volume_real_Ico_of_le h)
      (by norm_num [Real.volume_real_Ioo])
      (by simp [Real.volume_Icc]) u hu _ hδ.le (by linarith [hδ12])
  have hc : 5 * c ≤ 2 * N := by dsimp [c]; omega
  have hcR : 5 * (c : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hc
  have hcore₁ : (1 : ℝ) / 5 ≤ 1 - 2 * (c : ℝ) / (N : ℝ) := by
    have hh : 2 * (c : ℝ) / (N : ℝ) ≤ 4 / 5 := by
      rw [div_le_iff₀ hNR]
      linarith
    linarith
  have hpos : 0 < volume.real S := (by norm_num : (0 : ℝ) < 1 / 5).trans_le (hcore₁.trans hcore)
  obtain ⟨s, hs⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  change (0 < s ∧ s < 1) ∧ (∀ i, 1 / (N : ℝ) < gap ((u i : ℝ) * s)) at hs
  refine ⟨⟨hcore₁, hcore⟩, ?_, ?_, ?_, ?_⟩
  · intro hmono E parent hparent hbudget
    let g (i : Fin m) := Nat.gcd (w i) (w (parent i))
    let a (i : Fin m) := w i / g i
    let b (i : Fin m) := w (parent i) / g i
    let F := E.filter fun i => a i < p
    have hg (i : Fin m) : 0 < g i := Nat.gcd_pos_of_pos_left _ (hw i).1
    have ha (i : Fin m) : a i * g i = w i :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hb (i : Fin m) : b i * g i = w (parent i) :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hb0 (i : Fin m) : 0 < b i := by
      by_contra! h
      have he : b i = 0 := by omega
      have hbad := hb i
      rw [he, zero_mul] at hbad
      exact (ne_of_gt (hw (parent i)).1) hbad.symm
    have hsum : (∑ i ∈ F, 2 * p / (N * a i)) = ∑ i ∈ E, 2 * p / (N * a i) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hiF
      have hi' : p ≤ a i := by
        by_contra! h
        exact hiF (Finset.mem_filter.mpr ⟨hi, h⟩)
      apply Nat.div_eq_of_lt
      exact (Nat.mul_lt_mul_of_pos_right (by omega : 2 < N) hp.pos).trans_le
        (Nat.mul_le_mul_left N hi')
    have hF : m * (2 * p / N + 1) < p + ∑ i ∈ F, 2 * p / (N * a i) := by
      rw [hsum]
      exact hbudget
    obtain ⟨x, hx⟩ := Conjectures.LonelyRunner.WeightedRatioForestSafeShift
      N p hN hp hpN s u w hs.1.1 hs.1.2 hs.2 (fun j => (hw j).2) F a b (by
        intro i hi
        obtain ⟨hiE, hip⟩ := Finset.mem_filter.mp hi
        have hj := hparent i hiE
        have hab : b i ≤ a i := Nat.div_le_div_right (hmono hj).le
        have hcop : (a i).Coprime (b i) := Nat.coprime_div_gcd_div_gcd (hg i)
        refine ⟨parent i, hj, hb0 i, hab, hip, hcop, 1, 0, Or.inl rfl, ?_, ?_⟩
        · have h1 : ((a i : ℕ) : ℤ) * (g i : ℤ) = (w i : ℤ) := by exact_mod_cast ha i
          have h2 : ((b i : ℕ) : ℤ) * (g i : ℤ) = (w (parent i) : ℤ) := by exact_mod_cast hb i
          rw [← h1, ← h2]
          ring
        · have hba : (b i : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hab
          simp only [Int.cast_zero, zero_mul, Int.fract_zero, sub_zero, min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
          exact div_nonneg (sub_nonneg.mpr hba) hNR.le) hF
    refine ⟨((x.val : ℝ) + s) / (p : ℝ), hx.1, ?_, hx.2.2⟩
    intro i
    simpa only [Nat.cast_mul] using hx.2.1 i
  · intro q k hq hk hkq hrational hclasses
    have hq0 : 0 < q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    let z : ℝ := (k : ℝ) / (q : ℝ)
    let C := Finset.univ.image fun j : Fin m => foldedResidue (q * p) (w j)
    let B (r : ℕ) : Finset (Fin p) := Finset.univ.filter fun x =>
      gap ((r : ℝ) * ((z + x.val) / (p : ℝ))) ≤ 1 / (N : ℝ)
    have hcap (r : ℕ) (hr : r ∈ C) : (B r).card ≤ 2 * p / N + 1 := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr
      have heq : B r = Finset.univ.filter fun x : Fin p =>
          gap ((w j : ℝ) * ((z + x.val) / (p : ℝ))) ≤ 1 / (N : ℝ) := by
        ext x
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, ← hj]
        rw [fold_gap hp.pos hq0 k x.val (w j)]
      rw [heq]
      apply badCap hN0 hp (hw j).2 z
      intro x hx
      apply (near _ _).mp
      change gap ((w j : ℝ) * ((x.val : ℝ) + z) / (p : ℝ)) ≤ 1 / (N : ℝ)
      rw [mul_div_assoc, add_comm (x.val : ℝ) z]
      exact (Finset.mem_filter.mp hx).2
    have hsmall : (C.biUnion B).card < p :=
      (Finset.card_biUnion_le_card_mul _ _ _ hcap).trans_lt (class_budget hpN hclasses)
    obtain ⟨x, hx⟩ : ∃ x : Fin p, x ∉ C.biUnion B := by
      by_contra! he
      have hle : (Finset.univ : Finset (Fin p)) ⊆ C.biUnion B := fun x _ => he x
      have hc := Finset.card_le_card hle
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      omega
    refine ⟨x, div_pos (add_pos_of_pos_of_nonneg (div_pos (by exact_mod_cast hk) hqR)
      (by positivity)) hpR, ?_, ?_⟩
    · intro i
      change 1 / (N : ℝ) ≤ gap (((p * u i : ℕ) : ℝ) * ((z + x.val) / p))
      rw [shifts_core hp.pos]
      change 1 / (N : ℝ) ≤ ρ ((u i : ℝ) * ((k : ℝ) / (q : ℝ)))
      rw [← mul_div_assoc]
      exact hrational i
    · intro j
      change 1 / (N : ℝ) ≤ gap ((w j : ℝ) * ((z + x.val) / p))
      rw [fold_gap hp.pos hq0 k x.val (w j)]
      exact le_of_lt (lt_of_not_ge fun hb => hx (Finset.mem_biUnion.mpr
        ⟨foldedResidue (q * p) (w j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩))
  · intro a π σ hσ htern
    let v : Fin m → ℤ := fun i => w (π i)
    let h : Fin m → ℤ := fun j => a * 3 ^ (m - 1 - j.val)
    let A : Fin m → Fin m → ℝ := fun i j => (v i : ℝ) * (h j : ℝ) / (p : ℝ)
    have hclose (i : Fin m) :
        gap ((a : ℝ) * (v i : ℝ) / (p : ℝ) -
          (σ i : ℝ) * (1 / (3 : ℝ) ^ (m - i.val))) ≤
          (1 / (3 : ℝ) ^ (m - i.val)) / 6 := by
      have hv : (v i : ℝ) = (w (π i) : ℝ) := by simp [v]
      have heq : (σ i : ℝ) * (1 / (3 : ℝ) ^ (m - i.val)) =
          (σ i : ℝ) / (3 : ℝ) ^ (m - i.val) := by ring
      rw [hv, heq, div_div, mul_comm ((3 : ℝ) ^ (m - i.val)) 6]
      exact htern i
    have ht := Conjectures.LonelyRunner.TernaryResidueShift p m hp2 hm a v σ hσ hclose
    obtain ⟨ε, _, hε⟩ := Conjectures.LonelyRunner.ThreeChoiceShift m hm A σ hσ ht.1
      (fun i => (v i : ℝ) * s / (p : ℝ))
    let H : ℤ := ∑ j, ε j * h j
    let t : ℝ := (s + ((H % (p : ℤ) : ℤ) : ℝ)) / (p : ℝ)
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hh : (0 : ℝ) ≤ ((H % (p : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg H hpZ.ne'
    refine ⟨t, div_pos (add_pos_of_pos_of_nonneg hs.1.1 hh) hpR, ?_, ?_⟩
    · intro i
      have hf := (ht.2 s ε).1 (u i : ℤ)
      simp only [Int.cast_natCast] at hf
      change 1 / (N : ℝ) ≤ min (Int.fract (((p * u i : ℕ) : ℝ) * t))
        (1 - Int.fract (((p * u i : ℕ) : ℝ) * t))
      rw [Nat.cast_mul, show Int.fract ((p : ℝ) * (u i : ℝ) * t) =
        Int.fract ((u i : ℝ) * s) from hf]
      exact le_of_lt (hs.2 i)
    · intro j
      have hf : Int.fract ((v (π.symm j) : ℝ) * t) =
          Int.fract ((v (π.symm j) : ℝ) * s / (p : ℝ) +
            ∑ l, A (π.symm j) l * (ε l : ℝ)) := (ht.2 s ε).2 (π.symm j)
      have hg := hε (π.symm j)
      have hvj : (v (π.symm j) : ℝ) = (w j : ℝ) := by simp [v]
      change 1 / (N : ℝ) ≤ gap ((w j : ℝ) * t)
      rw [← hvj]
      change 1 / (N : ℝ) ≤ min (Int.fract ((v (π.symm j) : ℝ) * t))
        (1 - Int.fract ((v (π.symm j) : ℝ) * t))
      rw [hf]
      exact hδ12.trans hg
  · intro hphase
    obtain ⟨x, hx⟩ := hphase (fun j => ((w j : ℝ) * s) / (p : ℝ))
    let t : ℝ := (s + (x.val : ℝ)) / (p : ℝ)
    refine ⟨t, div_pos (add_pos_of_pos_of_nonneg hs.1.1 (by positivity)) hpR, ?_, ?_⟩
    · intro i
      change 1 / (N : ℝ) ≤ gap (((p * u i : ℕ) : ℝ) * ((s + (x.val : ℝ)) / p))
      rw [shifts_core hp.pos]
      exact le_of_lt (hs.2 i)
    · intro j
      have hz : (x * (w j : ZMod p)).val = x.val * w j % p := by
        have hcast : ((x.val : ℕ) : ZMod p) * (w j : ZMod p) =
            x * (w j : ZMod p) := by rw [ZMod.natCast_zmod_val]
        rw [← hcast, ← Nat.cast_mul, ZMod.val_natCast]
      have hmod := Nat.mod_add_div (x.val * w j) p
      have hmodR : (((x * (w j : ZMod p)).val : ℕ) : ℝ) +
            (p : ℝ) * ((x.val * w j / p : ℕ) : ℝ) = (x.val : ℝ) * (w j : ℝ) := by
        rw [hz]
        exact_mod_cast hmod
      have heq : (w j : ℝ) * t = ((w j : ℝ) * s) / (p : ℝ) +
          ((x * (w j : ZMod p)).val : ℝ) / (p : ℝ) +
          ((x.val * w j / p : ℕ) : ℝ) := by
        dsimp [t]
        field_simp
        linarith
      change 1 / (N : ℝ) ≤ gap ((w j : ℝ) * t)
      rw [heq, gap_add_nat]
      exact hx j
