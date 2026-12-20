import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.OrderedVisits.RotationalTube
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsBallVisits

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.OrderedVisitsRotationalTube
open scoped ENNReal NNReal Real

noncomputable section

/-! ### Dyadic grid helpers and discrete alternating ball visits -/

def dyadT (N k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 : ℝ≥0) ^ N

lemma dyadT_coe (N k : ℕ) : (dyadT N k : ℝ) = (k : ℝ) / (2 : ℝ) ^ N := by
  simp [dyadT]

lemma dyadT_mono (N : ℕ) : Monotone (fun k : ℕ => (dyadT N k : ℝ)) := fun a b hab => by
  dsimp only; rw [dyadT_coe, dyadT_coe]
  gcongr

lemma dyadT_strictMono (N : ℕ) : StrictMono (fun k : ℕ => (dyadT N k : ℝ)) := fun a b hab => by
  dsimp only; rw [dyadT_coe, dyadT_coe]
  gcongr

def dyadK (h : ℝ) (N : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ N * h⌉₊

lemma dyadK_pos {h : ℝ} (hh : 0 < h) (N : ℕ) : 0 < dyadK h N :=
  Nat.ceil_pos.mpr (by positivity)

lemma dyadT_lt_iff {h : ℝ} {N k : ℕ} :
    (dyadT N k : ℝ) < h ↔ k < dyadK h N := by
  rw [dyadT_coe, dyadK, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N), mul_comm]
  exact Nat.lt_ceil.symm

/-- Smallest index `k` with `start < k < K` satisfying `P k`, if one exists. -/
def nextIdx (K : ℕ) (P : ℕ → Prop) (start : ℕ) : Option ℕ := by
  classical
  exact if h : ((Finset.Ioo start K).filter P).Nonempty then
    some (((Finset.Ioo start K).filter P).min' h)
  else none

lemma nextIdx_eq_some_iff {K : ℕ} {P : ℕ → Prop} {start k : ℕ} :
    nextIdx K P start = some k ↔
      start < k ∧ k < K ∧ P k ∧ ∀ j : ℕ, start < j → j < k → ¬ P j := by
  classical
  unfold nextIdx
  split_ifs with hne
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := Finset.min'_mem _ hne
      rw [Finset.mem_filter, Finset.mem_Ioo] at hmem
      refine ⟨hmem.1.1, hmem.1.2, hmem.2, fun j hj1 hj2 hPj => ?_⟩
      have hjmem : j ∈ (Finset.Ioo start K).filter P :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj1, hj2.trans hmem.1.2⟩, hPj⟩
      exact not_le_of_gt hj2 (Finset.min'_le _ _ hjmem)
    · rintro ⟨hk1, hk2, hPk, hmin⟩
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk1, hk2⟩, hPk⟩)
      · by_contra hlt; push Not at hlt
        have hmem := Finset.min'_mem _ hne
        rw [Finset.mem_filter, Finset.mem_Ioo] at hmem
        exact hmin _ hmem.1.1 hlt hmem.2
  · simp only [false_iff]
    rintro ⟨hk1, hk2, hPk, _⟩
    exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk1, hk2⟩, hPk⟩⟩

/-- Alternating outer (`> 2 r`) and inner (`< r / 2`) discrete dyadic visit indices up to time `h`. -/
def outIdx (c : ℂ) (r h : ℝ) (N : ℕ) (w : ℂ) (f : Ω) : ℕ → Option ℕ
  | 0 => if 0 < dyadK h N then some 0 else none
  | n + 1 =>
    (outIdx c r h N w f n).bind fun j =>
      (nextIdx (dyadK h N) (fun k => ‖w + X f (dyadT N k : ℝ) - c‖ < r / 2) j).bind fun k =>
        nextIdx (dyadK h N) (fun j' => 2 * r < ‖w + X f (dyadT N j' : ℝ) - c‖) k

def hitIdx (c : ℂ) (r h : ℝ) (N : ℕ) (w : ℂ) (f : Ω) (n : ℕ) : Option ℕ :=
  (outIdx c r h N w f n).bind fun j =>
    nextIdx (dyadK h N) (fun k => ‖w + X f (dyadT N k : ℝ) - c‖ < r / 2) j

def VisitN (c : ℂ) (r h : ℝ) (N n : ℕ) (w : ℂ) (k : ℕ) : Set Ω :=
  {f : Ω | hitIdx c r h N w f n = some k}

lemma outIdx_succ_eq (c : ℂ) (r h : ℝ) (N : ℕ) (w : ℂ) (f : Ω) (n : ℕ) :
    outIdx c r h N w f (n + 1) =
      (hitIdx c r h N w f n).bind fun k =>
        nextIdx (dyadK h N) (fun j' => 2 * r < ‖w + X f (dyadT N j' : ℝ) - c‖) k := by
  simp only [outIdx, hitIdx, Option.bind_assoc]

lemma outIdx_lt_dyadK {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} {n j : ℕ}
    (hj : outIdx c r h N w f n = some j) : j < dyadK h N := by
  cases n with
  | zero =>
    unfold outIdx at hj
    split_ifs at hj with hpos
    · cases hj; exact hpos
  | succ n =>
    rw [outIdx_succ_eq] at hj
    cases hhit : hitIdx c r h N w f n with
    | none => rw [hhit] at hj; cases hj
    | some k =>
      rw [hhit, Option.bind_some, nextIdx_eq_some_iff] at hj
      exact hj.2.1

lemma hitIdx_lt_dyadK {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} {n k : ℕ}
    (hk : hitIdx c r h N w f n = some k) : k < dyadK h N := by
  unfold hitIdx at hk
  cases hout : outIdx c r h N w f n with
  | none => rw [hout] at hk; cases hk
  | some j =>
    rw [hout, Option.bind_some, nextIdx_eq_some_iff] at hk
    exact hk.2.1

lemma hitIdx_mem_ball {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} {n k : ℕ}
    (hk : hitIdx c r h N w f n = some k) :
    ‖w + X f (dyadT N k : ℝ) - c‖ < r / 2 := by
  unfold hitIdx at hk
  cases hout : outIdx c r h N w f n with
  | none => rw [hout] at hk; cases hk
  | some j =>
    rw [hout, Option.bind_some, nextIdx_eq_some_iff] at hk
    exact hk.2.2.1

lemma outIdx_lt_hitIdx {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} {n j k : ℕ}
    (hj : outIdx c r h N w f n = some j) (hk : hitIdx c r h N w f n = some k) : j < k := by
  unfold hitIdx at hk
  rw [hj, Option.bind_some, nextIdx_eq_some_iff] at hk
  exact hk.1

lemma hitIdx_lt_outIdx_succ {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} {n k j : ℕ}
    (hk : hitIdx c r h N w f n = some k) (hj : outIdx c r h N w f (n + 1) = some j) :
    k < j := by
  rw [outIdx_succ_eq, hk, Option.bind_some, nextIdx_eq_some_iff] at hj
  exact hj.1

lemma outIdx_strictMono_of_some {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} :
    ∀ {n₁ n₂ j₁ j₂ : ℕ}, n₁ < n₂ →
      outIdx c r h N w f n₁ = some j₁ → outIdx c r h N w f n₂ = some j₂ → j₁ < j₂ := by
  intro n₁ n₂
  induction n₂ with
  | zero => intro _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ m ih =>
    intro j₁ j₂ hlt h1 h2
    rw [outIdx_succ_eq] at h2
    cases hhit : hitIdx c r h N w f m with
    | none => rw [hhit] at h2; cases h2
    | some k =>
      rw [hhit, Option.bind_some, nextIdx_eq_some_iff] at h2
      unfold hitIdx at hhit
      cases hm : outIdx c r h N w f m with
      | none => rw [hm] at hhit; cases hhit
      | some jm =>
        rw [hm, Option.bind_some, nextIdx_eq_some_iff] at hhit
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · exact ((ih hlt' h1 hm).trans hhit.1).trans h2.1
        · rw [h1] at hm; cases hm
          exact hhit.1.trans h2.1

lemma outIdx_ge_index {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} :
    ∀ {n j : ℕ}, outIdx c r h N w f n = some j → n ≤ j := by
  intro n
  induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ n ih =>
    intro j hj
    rw [outIdx_succ_eq] at hj
    cases hhit : hitIdx c r h N w f n with
    | none => rw [hhit] at hj; cases hj
    | some k =>
      rw [hhit, Option.bind_some, nextIdx_eq_some_iff] at hj
      unfold hitIdx at hhit
      cases hn : outIdx c r h N w f n with
      | none => rw [hn] at hhit; cases hhit
      | some jn =>
        rw [hn, Option.bind_some, nextIdx_eq_some_iff] at hhit
        have h1 := ih hn
        omega

lemma hitIdx_none_of_ge {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} {n : ℕ}
    (hn : dyadK h N ≤ n) : hitIdx c r h N w f n = none := by
  cases hhit : hitIdx c r h N w f n with
  | none => rfl
  | some k =>
    unfold hitIdx at hhit
    cases hout : outIdx c r h N w f n with
    | none => rw [hout] at hhit; cases hhit
    | some j =>
      rw [hout, Option.bind_some, nextIdx_eq_some_iff] at hhit
      have hge := outIdx_ge_index hout
      omega

lemma outIdx_congr_of_eq_le {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f₁ f₂ : Ω} :
    ∀ (n k : ℕ), (∀ i ≤ k, X f₁ (dyadT N i : ℝ) = X f₂ (dyadT N i : ℝ)) →
      (outIdx c r h N w f₁ n = some k ↔ outIdx c r h N w f₂ n = some k) := by
  intro n
  induction n with
  | zero =>
    intro k _; simp [outIdx]
  | succ n ih =>
    intro k hEq
    have hhit_congr : ∀ m ≤ k, (hitIdx c r h N w f₁ n = some m ↔ hitIdx c r h N w f₂ n = some m) := by
      intro m hmk
      unfold hitIdx
      constructor
      · intro h1
        cases hj : outIdx c r h N w f₁ n with
        | none => rw [hj] at h1; cases h1
        | some j =>
          rw [hj, Option.bind_some, nextIdx_eq_some_iff] at h1
          have hjm : j ≤ k := h1.1.le.trans hmk
          have hj2 : outIdx c r h N w f₂ n = some j :=
            (ih j (fun i hi => hEq i (hi.trans hjm))).mp hj
          rw [hj2, Option.bind_some, nextIdx_eq_some_iff]
          refine ⟨h1.1, h1.2.1, ?_, fun i hi1 hi2 => ?_⟩
          · rw [← hEq m hmk]; exact h1.2.2.1
          · rw [← hEq i (hi2.le.trans hmk)]; exact h1.2.2.2 i hi1 hi2
      · intro h2
        cases hj : outIdx c r h N w f₂ n with
        | none => rw [hj] at h2; cases h2
        | some j =>
          rw [hj, Option.bind_some, nextIdx_eq_some_iff] at h2
          have hjm : j ≤ k := h2.1.le.trans hmk
          have hj1 : outIdx c r h N w f₁ n = some j :=
            (ih j (fun i hi => hEq i (hi.trans hjm))).mpr hj
          rw [hj1, Option.bind_some, nextIdx_eq_some_iff]
          refine ⟨h2.1, h2.2.1, ?_, fun i hi1 hi2 => ?_⟩
          · rw [hEq m hmk]; exact h2.2.2.1
          · rw [hEq i (hi2.le.trans hmk)]; exact h2.2.2.2 i hi1 hi2
    rw [outIdx_succ_eq, outIdx_succ_eq]
    constructor
    · intro h1
      cases hm : hitIdx c r h N w f₁ n with
      | none => rw [hm] at h1; cases h1
      | some m =>
        rw [hm, Option.bind_some, nextIdx_eq_some_iff] at h1
        have hm2 : hitIdx c r h N w f₂ n = some m := (hhit_congr m h1.1.le).mp hm
        rw [hm2, Option.bind_some, nextIdx_eq_some_iff]
        refine ⟨h1.1, h1.2.1, ?_, fun i hi1 hi2 => ?_⟩
        · rw [← hEq k le_rfl]; exact h1.2.2.1
        · rw [← hEq i hi2.le]; exact h1.2.2.2 i hi1 hi2
    · intro h2
      cases hm : hitIdx c r h N w f₂ n with
      | none => rw [hm] at h2; cases h2
      | some m =>
        rw [hm, Option.bind_some, nextIdx_eq_some_iff] at h2
        have hm1 : hitIdx c r h N w f₁ n = some m := (hhit_congr m h2.1.le).mpr hm
        rw [hm1, Option.bind_some, nextIdx_eq_some_iff]
        refine ⟨h2.1, h2.2.1, ?_, fun i hi1 hi2 => ?_⟩
        · rw [hEq k le_rfl]; exact h2.2.2.1
        · rw [hEq i hi2.le]; exact h2.2.2.2 i hi1 hi2

lemma stop_visitN (c : ℂ) (r h : ℝ) (N n : ℕ) (w : ℂ) (k : ℕ) :
    stopMap2 (dyadT N k) ⁻¹' VisitN c r h N n w k = VisitN c r h N n w k := by
  ext f
  simp only [Set.mem_preimage, VisitN, Set.mem_ofPred_eq]
  have hEq : ∀ i ≤ k, X (stopMap2 (dyadT N k) f) (dyadT N i : ℝ) = X f (dyadT N i : ℝ) :=
    fun i hi => X_stopMap2_of_le (dyadT N k) f (dyadT_mono N hi)
  unfold hitIdx
  constructor
  · intro h1
    cases hj : outIdx c r h N w (stopMap2 (dyadT N k) f) n with
    | none => rw [hj] at h1; cases h1
    | some j =>
      rw [hj, Option.bind_some, nextIdx_eq_some_iff] at h1
      have hj2 : outIdx c r h N w f n = some j :=
        (outIdx_congr_of_eq_le n j (fun i hi => hEq i (hi.trans h1.1.le))).mp hj
      rw [hj2, Option.bind_some, nextIdx_eq_some_iff]
      refine ⟨h1.1, h1.2.1, ?_, fun i hi1 hi2 => ?_⟩
      · rw [← hEq k le_rfl]; exact h1.2.2.1
      · rw [← hEq i hi2.le]; exact h1.2.2.2 i hi1 hi2
  · intro h2
    cases hj : outIdx c r h N w f n with
    | none => rw [hj] at h2; cases h2
    | some j =>
      rw [hj, Option.bind_some, nextIdx_eq_some_iff] at h2
      have hj1 : outIdx c r h N w (stopMap2 (dyadT N k) f) n = some j :=
        (outIdx_congr_of_eq_le n j (fun i hi => hEq i (hi.trans h2.1.le))).mpr hj
      rw [hj1, Option.bind_some, nextIdx_eq_some_iff]
      refine ⟨h2.1, h2.2.1, ?_, fun i hi1 hi2 => ?_⟩
      · rw [hEq k le_rfl]; exact h2.2.2.1
      · rw [hEq i hi2.le]; exact h2.2.2.2 i hi1 hi2

lemma disj_visitN (c : ℂ) (r h : ℝ) (N n : ℕ) (w : ℂ) :
    Pairwise fun k₁ k₂ => Disjoint (VisitN c r h N n w k₁) (VisitN c r h N n w k₂) :=
  fun k₁ k₂ hne => by
    dsimp only; rw [Set.disjoint_left]
    intro f h1 h2
    simp only [VisitN, Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact hne (Option.some.inj h2)

lemma measurableSet_prod_outIdx (c : ℂ) (r h : ℝ) (N : ℕ) :
    ∀ (n j : ℕ), MeasurableSet {wf : ℂ × Ω | outIdx c r h N wf.1 wf.2 n = some j} := by
  intro n
  induction n with
  | zero =>
    intro j
    by_cases hcond : 0 < dyadK h N ∧ j = 0
    · have heq : {wf : ℂ × Ω | outIdx c r h N wf.1 wf.2 0 = some j} = Set.univ := by
        ext ⟨w, f⟩; simp [outIdx, hcond.1, hcond.2]
      rw [heq]; exact MeasurableSet.univ
    · have heq : {wf : ℂ × Ω | outIdx c r h N wf.1 wf.2 0 = some j} = ∅ := by
        ext ⟨w, f⟩
        simp only [outIdx, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs with hpos
        · simp only [Option.some.injEq]; intro h0; exact hcond ⟨hpos, h0.symm⟩
        · simp
      rw [heq]; exact MeasurableSet.empty
  | succ n ih =>
    have hm_hit : ∀ k : ℕ, MeasurableSet {wf : ℂ × Ω | hitIdx c r h N wf.1 wf.2 n = some k} := by
      intro k
      have heq : {wf : ℂ × Ω | hitIdx c r h N wf.1 wf.2 n = some k} =
          ⋃ j ∈ Finset.range k,
            {wf : ℂ × Ω | outIdx c r h N wf.1 wf.2 n = some j} ∩
            ({wf : ℂ × Ω | k < dyadK h N} ∩
             {wf : ℂ × Ω | ‖wf.1 + X wf.2 (dyadT N k : ℝ) - c‖ < r / 2} ∩
             ⋂ i ∈ Finset.Ioo j k, {wf : ℂ × Ω | ¬ (‖wf.1 + X wf.2 (dyadT N i : ℝ) - c‖ < r / 2)}) := by
        ext ⟨w, f⟩
        simp only [hitIdx, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
          Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioo]
        constructor
        · intro h1
          cases hj : outIdx c r h N w f n with
          | none => rw [hj] at h1; cases h1
          | some j =>
            rw [hj, Option.bind_some, nextIdx_eq_some_iff] at h1
            exact ⟨j, h1.1, rfl, ⟨⟨h1.2.1, h1.2.2.1⟩, fun i hi => h1.2.2.2 i hi.1 hi.2⟩⟩
        · rintro ⟨j, hjk, hj, ⟨hk, hPk⟩, hmin⟩
          rw [hj, Option.bind_some, nextIdx_eq_some_iff]
          exact ⟨hjk, hk, hPk, fun i hi1 hi2 => hmin i ⟨hi1, hi2⟩⟩
      rw [heq]
      refine Finset.measurableSet_biUnion _ fun j _ => (ih j).inter ?_
      have hm_norm : ∀ i : ℕ, Measurable (fun wf : ℂ × Ω => ‖wf.1 + X wf.2 (dyadT N i : ℝ) - c‖) := fun i =>
        ((measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).sub measurable_const).norm
      refine ((MeasurableSet.const _).inter (measurableSet_lt (hm_norm k) measurable_const)).inter ?_
      exact Finset.measurableSet_biInter _ fun i _ => (measurableSet_lt (hm_norm i) measurable_const).compl
    intro j
    have heq : {wf : ℂ × Ω | outIdx c r h N wf.1 wf.2 (n + 1) = some j} =
        ⋃ k ∈ Finset.range j,
          {wf : ℂ × Ω | hitIdx c r h N wf.1 wf.2 n = some k} ∩
          ({wf : ℂ × Ω | j < dyadK h N} ∩
           {wf : ℂ × Ω | 2 * r < ‖wf.1 + X wf.2 (dyadT N j : ℝ) - c‖} ∩
           ⋂ i ∈ Finset.Ioo k j, {wf : ℂ × Ω | ¬ (2 * r < ‖wf.1 + X wf.2 (dyadT N i : ℝ) - c‖)}) := by
      ext ⟨w, f⟩
      simp only [outIdx_succ_eq, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioo]
      constructor
      · intro h1
        cases hk : hitIdx c r h N w f n with
        | none => rw [hk] at h1; cases h1
        | some k =>
          rw [hk, Option.bind_some, nextIdx_eq_some_iff] at h1
          exact ⟨k, h1.1, rfl, ⟨⟨h1.2.1, h1.2.2.1⟩, fun i hi => h1.2.2.2 i hi.1 hi.2⟩⟩
      · rintro ⟨k, hkj, hk, ⟨hjK, hPj⟩, hmin⟩
        rw [hk, Option.bind_some, nextIdx_eq_some_iff]
        exact ⟨hkj, hjK, hPj, fun i hi1 hi2 => hmin i ⟨hi1, hi2⟩⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun k _ => (hm_hit k).inter ?_
    have hm_norm : ∀ i : ℕ, Measurable (fun wf : ℂ × Ω => ‖wf.1 + X wf.2 (dyadT N i : ℝ) - c‖) := fun i =>
      ((measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).sub measurable_const).norm
    refine ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (hm_norm j))).inter ?_
    exact Finset.measurableSet_biInter _ fun i _ => (measurableSet_lt measurable_const (hm_norm i)).compl

lemma measurableSet_prod_visitN (c : ℂ) (r h : ℝ) (N n k : ℕ) :
    MeasurableSet {wf : ℂ × Ω | wf.2 ∈ VisitN c r h N n wf.1 k} := by
  have heq : {wf : ℂ × Ω | wf.2 ∈ VisitN c r h N n wf.1 k} =
      ⋃ j ∈ Finset.range k,
        {wf : ℂ × Ω | outIdx c r h N wf.1 wf.2 n = some j} ∩
        ({wf : ℂ × Ω | k < dyadK h N} ∩
         {wf : ℂ × Ω | ‖wf.1 + X wf.2 (dyadT N k : ℝ) - c‖ < r / 2} ∩
         ⋂ i ∈ Finset.Ioo j k, {wf : ℂ × Ω | ¬ (‖wf.1 + X wf.2 (dyadT N i : ℝ) - c‖ < r / 2)}) := by
    ext ⟨w, f⟩
    simp only [VisitN, hitIdx, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioo]
    constructor
    · intro h1
      cases hj : outIdx c r h N w f n with
      | none => rw [hj] at h1; cases h1
      | some j =>
        rw [hj, Option.bind_some, nextIdx_eq_some_iff] at h1
        exact ⟨j, h1.1, rfl, ⟨⟨h1.2.1, h1.2.2.1⟩, fun i hi => h1.2.2.2 i hi.1 hi.2⟩⟩
    · rintro ⟨j, hjk, hj, ⟨hk, hPk⟩, hmin⟩
      rw [hj, Option.bind_some, nextIdx_eq_some_iff]
      exact ⟨hjk, hk, hPk, fun i hi1 hi2 => hmin i ⟨hi1, hi2⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun j _ => (measurableSet_prod_outIdx c r h N n j).inter ?_
  have hm_norm : ∀ i : ℕ, Measurable (fun wf : ℂ × Ω => ‖wf.1 + X wf.2 (dyadT N i : ℝ) - c‖) := fun i =>
    ((measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).sub measurable_const).norm
  refine ((MeasurableSet.const _).inter (measurableSet_lt (hm_norm k) measurable_const)).inter ?_
  exact Finset.measurableSet_biInter _ fun i _ => (measurableSet_lt (hm_norm i) measurable_const).compl

lemma measurableSet_visitN (c : ℂ) (r h : ℝ) (N n : ℕ) (w : ℂ) (k : ℕ) :
    MeasurableSet (VisitN c r h N n w k) := by
  have hf : Measurable (fun f : Ω => (w, f)) := measurable_const.prodMk measurable_id
  have h1 := (measurableSet_prod_visitN c r h N n k).preimage hf
  have heq : (fun f : Ω => (w, f)) ⁻¹' {wf : ℂ × Ω | wf.2 ∈ VisitN c r h N n wf.1 k} =
      VisitN c r h N n w k := by ext f; rfl
  rwa [heq] at h1

/-- Pathwise existence of an alternating visit between an outer step `k_a` and inner step `k_1`. -/
lemma exists_visitN_between {c : ℂ} {r h : ℝ} (hh : 0 < h) {N : ℕ} {w : ℂ} {f : Ω}
    {k_a k_1 : ℕ} (hka_lt : k_a < k_1) (hk1_K : k_1 < dyadK h N)
    (hka_out : 2 * r < ‖w + X f (dyadT N k_a : ℝ) - c‖)
    (hk1_in : ‖w + X f (dyadT N k_1 : ℝ) - c‖ < r / 2) :
    ∃ n k : ℕ, k_a < k ∧ k ≤ k_1 ∧ f ∈ VisitN c r h N n w k := by
  classical
  let S : Finset ℕ := (Finset.range (dyadK h N + 1)).filter
    (fun n => ∃ j ≤ k_a, outIdx c r h N w f n = some j)
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), 0, Nat.zero_le _, ?_⟩⟩
    simp [outIdx, dyadK_pos hh N]
  set n₀ : ℕ := S.max' hS_ne
  have hn₀_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  obtain ⟨j₀, hj₀_le, hj₀_eq⟩ := hn₀_mem.2
  have hj₀_lt : j₀ < k_1 := hj₀_le.trans_lt hka_lt
  -- Since `k_1` satisfies `j₀ < k_1 < dyadK h N` and inner condition, `hitIdx ... n₀` is `some k` with `k ≤ k_1`
  have hne_hit : ((Finset.Ioo j₀ (dyadK h N)).filter
      (fun k => ‖w + X f (dyadT N k : ℝ) - c‖ < r / 2)).Nonempty :=
    ⟨k_1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj₀_lt, hk1_K⟩, hk1_in⟩⟩
  set k : ℕ := ((Finset.Ioo j₀ (dyadK h N)).filter
    (fun k => ‖w + X f (dyadT N k : ℝ) - c‖ < r / 2)).min' hne_hit
  have hk_eq : hitIdx c r h N w f n₀ = some k := by
    unfold hitIdx
    rw [hj₀_eq, Option.bind_some]
    unfold nextIdx
    simp only [hne_hit, ↓reduceDIte, k]
  have hk_le : k ≤ k_1 :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj₀_lt, hk1_K⟩, hk1_in⟩)
  have hk_gt : k_a < k := by
    by_contra hle; push Not at hle
    have hlt_ka : k < k_a := lt_of_le_of_ne hle fun heq => by
      have hin := hitIdx_mem_ball hk_eq
      rw [heq] at hin
      have hr0 : 0 ≤ r := by
        have hnn : 0 ≤ ‖w + X f (dyadT N k_1 : ℝ) - c‖ := norm_nonneg _
        linarith
      linarith
    have hne_out : ((Finset.Ioo k (dyadK h N)).filter
        (fun j => 2 * r < ‖w + X f (dyadT N j : ℝ) - c‖)).Nonempty :=
      ⟨k_a, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlt_ka, hka_lt.trans hk1_K⟩, hka_out⟩⟩
    set j₁ : ℕ := ((Finset.Ioo k (dyadK h N)).filter
      (fun j => 2 * r < ‖w + X f (dyadT N j : ℝ) - c‖)).min' hne_out
    have hj₁_eq : outIdx c r h N w f (n₀ + 1) = some j₁ := by
      rw [outIdx_succ_eq, hk_eq, Option.bind_some]
      unfold nextIdx
      simp only [hne_out, ↓reduceDIte, j₁]
    have hj₁_le : j₁ ≤ k_a :=
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlt_ka, hka_lt.trans hk1_K⟩, hka_out⟩)
    have hn₁_lt : n₀ + 1 < dyadK h N + 1 := by
      have := outIdx_ge_index hj₁_eq
      have := outIdx_lt_dyadK hj₁_eq
      omega
    have hn₁_mem : n₀ + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn₁_lt, j₁, hj₁_le, hj₁_eq⟩
    exact not_le_of_gt (Nat.lt_succ_self n₀) (Finset.le_max' S (n₀ + 1) hn₁_mem)
  exact ⟨n₀, k, hk_gt, hk_le, hk_eq⟩

/-! ### 2D Gaussian heat-kernel bound for ball occupation time -/

lemma prob_add_X_mem_ball_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) {w c : ℂ} (hwc : 2 * r ≤ dist w c) :
    (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ≤
      ENNReal.ofReal ((r ^ 2 / t) * Real.exp (-(r ^ 2) / (2 * t))) := by
  let μ := P.prod P
  set v : ℝ≥0 := t.toNNReal
  have hv_coe : (v : ℝ) = t := Real.coe_toNNReal t ht.le
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, NNReal.coe_zero] at hv_coe; linarith
  -- Law of `f ↦ (f.1 v, f.2 v)` under `P.prod P` is `(gaussianReal 0 v).prod (gaussianReal 0 v)`
  have hlaw1 : P.map (fun x : F => x v) = gaussianReal 0 v := (hB.hasLaw_eval v).map_eq
  have hmeas2 : Measurable (fun f : Ω => (f.1 v, f.2 v)) :=
    ((ContinuousMap.measurable_eval v).comp measurable_fst).prodMk
      ((ContinuousMap.measurable_eval v).comp measurable_snd)
  have hlaw2 : μ.map (fun f : Ω => (f.1 v, f.2 v)) = (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    have hcomp : (fun f : Ω => (f.1 v, f.2 v)) = Prod.map (fun x : F => x v) (fun x : F => x v) := rfl
    rw [hcomp, ← Measure.map_prod_map _ _ (ContinuousMap.measurable_eval v) (ContinuousMap.measurable_eval v), hlaw1]
  -- Translate the ball condition to `(ℝ × ℝ)`
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | w + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Metric.ball c r}
  have hS_meas : MeasurableSet S := by
    refine Metric.isOpen_ball.measurableSet.preimage ?_
    exact measurable_const.add ((Complex.measurable_ofReal.comp measurable_fst).add
      ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const))
  have hpre : {f : Ω | w + X f t ∈ Metric.ball c r} = (fun f : Ω => (f.1 v, f.2 v)) ⁻¹' S := by
    ext f; simp [S, X, v]
  rw [hpre]
  have hmap_eq : μ ((fun f : Ω => (f.1 v, f.2 v)) ⁻¹' S) = ((gaussianReal 0 v).prod (gaussianReal 0 v)) S := by
    rw [← hlaw2, Measure.map_apply hmeas2 hS_meas]
  change μ ((fun f : Ω => (f.1 v, f.2 v)) ⁻¹' S) ≤ _
  rw [hmap_eq]
  -- Write `(gaussianReal 0 v).prod (gaussianReal 0 v)` as `withDensity` of `volume.prod volume`
  rw [gaussianReal_of_var_ne_zero 0 hv_ne, MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 v)
    (measurable_gaussianPDF 0 v), withDensity_apply _ hS_meas]
  -- Pointwise bound on `S` and containment `S ⊆ Icc (c.re - w.re - r) (c.re - w.re + r) ×ˢ Icc (c.im - w.im - r) (c.im - w.im + r)`
  set Box : Set (ℝ × ℝ) :=
    Set.Icc (c.re - w.re - r) (c.re - w.re + r) ×ˢ Set.Icc (c.im - w.im - r) (c.im - w.im + r)
  have hS_sub : S ⊆ Box := by
    rintro ⟨x, y⟩ hp
    have hdist : dist (w + ((x : ℂ) + (y : ℂ) * Complex.I)) c < r := Metric.mem_ball.mp hp
    rw [dist_eq_norm] at hdist
    have hre : |(w + ((x : ℂ) + (y : ℂ) * Complex.I) - c).re| < r :=
      (Complex.abs_re_le_norm _).trans_lt hdist
    have him : |(w + ((x : ℂ) + (y : ℂ) * Complex.I) - c).im| < r :=
      (Complex.abs_im_le_norm _).trans_lt hdist
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im] at hre him
    rw [abs_lt] at hre him
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpt : ∀ p ∈ S,
      gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2 ≤
        ENNReal.ofReal ((1 / (2 * Real.pi * t)) * Real.exp (-(r ^ 2) / (2 * t))) := by
    rintro ⟨x, y⟩ hp
    have hdist_wc : r ≤ ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
      have h1 : dist (w + ((x : ℂ) + (y : ℂ) * Complex.I)) c < r := Metric.mem_ball.mp hp
      have h2 := dist_triangle w (w + ((x : ℂ) + (y : ℂ) * Complex.I)) c
      have h3 : dist w (w + ((x : ℂ) + (y : ℂ) * Complex.I)) = ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
        rw [dist_eq_norm, show w - (w + ((x : ℂ) + (y : ℂ) * Complex.I)) = -((x : ℂ) + (y : ℂ) * Complex.I) by ring,
          norm_neg]
      linarith
    have hsq : r ^ 2 ≤ x ^ 2 + y ^ 2 := by
      have h1 : r ^ 2 ≤ ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 :=
        pow_le_pow_left₀ hr.le hdist_wc 2
      have h2 : ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      linarith
    simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal, sub_zero, hv_coe]
    have hprod_sqrt : (√(2 * Real.pi * t))⁻¹ * (√(2 * Real.pi * t))⁻¹ = 1 / (2 * Real.pi * t) := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    have hprod_exp : Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-(y ^ 2) / (2 * t)) =
        Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (√(2 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (2 * t)) *
          ((√(2 * Real.pi * t))⁻¹ * Real.exp (-y ^ 2 / (2 * t)))
        = ((√(2 * Real.pi * t))⁻¹ * (√(2 * Real.pi * t))⁻¹) *
          (Real.exp (-x ^ 2 / (2 * t)) * Real.exp (-y ^ 2 / (2 * t))) := by ring
      _ = (1 / (2 * Real.pi * t)) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) := by
          rw [hprod_sqrt, hprod_exp]
      _ ≤ (1 / (2 * Real.pi * t)) * Real.exp (-(r ^ 2) / (2 * t)) := by
          gcongr
  have hvol_box : (volume.prod volume) Box = ENNReal.ofReal (4 * r ^ 2) := by
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have h1 : c.re - w.re + r - (c.re - w.re - r) = 2 * r := by ring
    have h2 : c.im - w.im + r - (c.im - w.im - r) = 2 * r := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc ∫⁻ p in S, gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2 ∂(volume.prod volume)
      ≤ ∫⁻ _ in S, ENNReal.ofReal ((1 / (2 * Real.pi * t)) * Real.exp (-(r ^ 2) / (2 * t)))
          ∂(volume.prod volume) := setLIntegral_mono' hS_meas hpt
    _ = ENNReal.ofReal ((1 / (2 * Real.pi * t)) * Real.exp (-(r ^ 2) / (2 * t))) *
          (volume.prod volume) S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ((1 / (2 * Real.pi * t)) * Real.exp (-(r ^ 2) / (2 * t))) *
          (volume.prod volume) Box := mul_le_mul_of_nonneg_left (measure_mono hS_sub) zero_le
    _ = ENNReal.ofReal ((4 * r ^ 2 / (2 * Real.pi * t)) * Real.exp (-(r ^ 2) / (2 * t))) := by
          rw [hvol_box, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
    _ ≤ ENNReal.ofReal ((r ^ 2 / t) * Real.exp (-(r ^ 2) / (2 * t))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpi : 2 ≤ Real.pi := Real.two_le_pi
          have hfac : 4 * r ^ 2 / (2 * Real.pi * t) ≤ r ^ 2 / t := by
            rw [div_le_div_iff₀ (by positivity) ht]
            have hmul : 4 * (r ^ 2 * t) ≤ 2 * Real.pi * (r ^ 2 * t) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le

lemma lintegral_ball_time_le_gen {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {h r A : ℝ} (hh : 0 < h) (hr : 0 < r) (hA : 1 ≤ A) {w c : ℂ} (hwc : 2 * r ≤ dist w c) :
    (∫⁻ t in Set.Ioo (0 : ℝ) (2 * h), (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume) ≤
      ENNReal.ofReal (min h (r ^ 2 / A) * (4 * A * (1 + max 0 (Real.log (Real.sqrt h / r))))) := by
  have hpt_all : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * h),
      (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ≤
        ENNReal.ofReal ((r ^ 2 / t) * Real.exp (-(r ^ 2) / (2 * t))) :=
    fun t ht => prob_add_X_mem_ball_le hB ht.1 hr hwc
  have hexp_le2 : ∀ t : ℝ, 0 < t → (r ^ 2 / t) * Real.exp (-(r ^ 2) / (2 * t)) ≤ 2 := by
    intro t ht
    have hu : 0 < r ^ 2 / (2 * t) := by positivity
    have h1 : Real.exp (-(r ^ 2) / (2 * t)) ≤ (r ^ 2 / (2 * t))⁻¹ := by
      rw [show -(r ^ 2) / (2 * t) = -(r ^ 2 / (2 * t)) by ring, Real.exp_neg]
      exact inv_anti₀ hu (by linarith [Real.add_one_le_exp (r ^ 2 / (2 * t))])
    have h2 : (r ^ 2 / t) * (r ^ 2 / (2 * t))⁻¹ = 2 := by
      field_simp [ht.ne', hr.ne']
    calc (r ^ 2 / t) * Real.exp (-(r ^ 2) / (2 * t))
        ≤ (r ^ 2 / t) * (r ^ 2 / (2 * t))⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 := h2
  by_cases hsmall : h ≤ r ^ 2 / A
  · have hmin : min h (r ^ 2 / A) = h := min_eq_left hsmall
    rw [hmin]
    calc (∫⁻ t in Set.Ioo (0 : ℝ) (2 * h), (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume)
        ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) (2 * h), ENNReal.ofReal 2 ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht =>
            (hpt_all t ht).trans (ENNReal.ofReal_le_ofReal (hexp_le2 t ht.1))
      _ = ENNReal.ofReal 2 * volume (Set.Ioo (0 : ℝ) (2 * h)) := setLIntegral_const _ _
      _ = ENNReal.ofReal (4 * h) := by
          rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (h * (4 * A * (1 + max 0 (Real.log (Real.sqrt h / r))))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hnn : 0 ≤ max 0 (Real.log (Real.sqrt h / r)) := le_max_left _ _
          have h1 : 4 ≤ 4 * A * (1 + max 0 (Real.log (Real.sqrt h / r))) := by nlinarith
          nlinarith
  · push Not at hsmall
    have hmin : min h (r ^ 2 / A) = r ^ 2 / A := min_eq_right hsmall.le
    rw [hmin]
    set t₀ : ℝ := min (2 * h) (r ^ 2)
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
    have hsplit : Set.Ioo (0 : ℝ) (2 * h) ⊆ Set.Ioo 0 t₀ ∪ Set.Ico t₀ (2 * h) := by
      intro t ht
      by_cases hlt : t < t₀
      · exact Or.inl ⟨ht.1, hlt⟩
      · exact Or.inr ⟨not_lt.mp hlt, ht.2⟩
    have hpart1 : (∫⁻ t in Set.Ioo (0 : ℝ) t₀, (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume) ≤
        ENNReal.ofReal (2 * r ^ 2) := by
      calc (∫⁻ t in Set.Ioo (0 : ℝ) t₀, (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume)
          ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) t₀, ENNReal.ofReal 2 ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht =>
              (hpt_all t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).trans
                (ENNReal.ofReal_le_ofReal (hexp_le2 t ht.1))
        _ = ENNReal.ofReal (2 * t₀) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal (2 * r ^ 2) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (2 * h) (r ^ 2)])
    have hpart2 : (∫⁻ t in Set.Ico t₀ (2 * h), (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume) ≤
        ENNReal.ofReal (r ^ 2 * (1 + 2 * max 0 (Real.log (Real.sqrt h / r)))) := by
      by_cases hbig : r ^ 2 < 2 * h
      · have ht₀_eq : t₀ = r ^ 2 := min_eq_right hbig.le
        rw [ht₀_eq]
        have hdom : ∀ t ∈ Set.Ico (r ^ 2) (2 * h),
            (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ≤ ENNReal.ofReal (r ^ 2 * t⁻¹) := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          refine (hpt_all t ⟨ht_pos, ht.2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
          have hexp1 : Real.exp (-(r ^ 2) / (2 * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by positivity))
          rw [div_eq_mul_inv]
          exact mul_le_of_le_one_right (by positivity) hexp1
        have hint : IntervalIntegrable (fun t : ℝ => r ^ 2 * t⁻¹) volume (r ^ 2) (2 * h) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hbig.le]
          exact continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le (by positivity) ht.1).ne')
        have hval : ∫ t in (r ^ 2)..(2 * h), r ^ 2 * t⁻¹ = r ^ 2 * Real.log (2 * h / r ^ 2) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) (by positivity)]
        have hlint_eq : (∫⁻ t in Set.Ico (r ^ 2) (2 * h), ENNReal.ofReal (r ^ 2 * t⁻¹) ∂volume) =
            ENNReal.ofReal (r ^ 2 * Real.log (2 * h / r ^ 2)) := by
          rw [setLIntegral_congr Ico_ae_eq_Ioc]
          have hnn_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (r ^ 2) (2 * h))), 0 ≤ r ^ 2 * t⁻¹ := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            have ht_pos : 0 < t := lt_trans (by positivity) ht.1
            positivity
          rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn_ae,
            ← intervalIntegral.integral_of_le hbig.le, hval]
        have hlog_eq : Real.log (2 * h / r ^ 2) = Real.log 2 + 2 * Real.log (Real.sqrt h / r) := by
          have hsq : 2 * h / r ^ 2 = 2 * (Real.sqrt h / r) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hh.le]; ring
          rw [hsq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (∫⁻ t in Set.Ico (r ^ 2) (2 * h), (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume)
            ≤ ∫⁻ t in Set.Ico (r ^ 2) (2 * h), ENNReal.ofReal (r ^ 2 * t⁻¹) ∂volume :=
              setLIntegral_mono' measurableSet_Ico hdom
          _ = ENNReal.ofReal (r ^ 2 * Real.log (2 * h / r ^ 2)) := hlint_eq
          _ ≤ ENNReal.ofReal (r ^ 2 * (1 + 2 * max 0 (Real.log (Real.sqrt h / r)))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hlog_eq]
              have hle_max : Real.log (Real.sqrt h / r) ≤ max 0 (Real.log (Real.sqrt h / r)) := le_max_right _ _
              nlinarith [sq_nonneg r]
      · have hemp : Set.Ico t₀ (2 * h) = ∅ := by
          have ht₀_eq : t₀ = 2 * h := min_eq_left (not_lt.mp hbig)
          rw [ht₀_eq, Set.Ico_self]
        rw [hemp, setLIntegral_empty]; exact zero_le
    calc (∫⁻ t in Set.Ioo (0 : ℝ) (2 * h), (P.prod P) {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume)
        ≤ (∫⁻ t in Set.Ioo (0 : ℝ) t₀, _ ∂volume) + (∫⁻ t in Set.Ico t₀ (2 * h), _ ∂volume) :=
          (lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal (2 * r ^ 2) +
            ENNReal.ofReal (r ^ 2 * (1 + 2 * max 0 (Real.log (Real.sqrt h / r)))) := by
          exact add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (r ^ 2 * (3 + 2 * max 0 (Real.log (Real.sqrt h / r)))) := by
          rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (sq_nonneg _) (by linarith [le_max_left 0 (Real.log (Real.sqrt h / r))]))]
          congr 1; ring
      _ ≤ ENNReal.ofReal (r ^ 2 / A * (4 * A * (1 + max 0 (Real.log (Real.sqrt h / r))))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hnn : 0 ≤ max 0 (Real.log (Real.sqrt h / r)) := le_max_left _ _
          have hcancel : r ^ 2 / A * (4 * A * (1 + max 0 (Real.log (Real.sqrt h / r)))) =
              r ^ 2 * (4 + 4 * max 0 (Real.log (Real.sqrt h / r))) := by
            field_simp [show A ≠ 0 by linarith]
          rw [hcancel]
          nlinarith [sq_nonneg r]

/-! ### Main occupation-time bound for alternating visits `∑' n, μ (⋃ k, VisitN ... n w k)` -/

private lemma outIdx_some_of_le {c : ℂ} {r h : ℝ} {N : ℕ} {w : ℂ} {f : Ω} :
    ∀ {b jb m : ℕ}, m ≤ b → outIdx c r h N w f b = some jb →
      ∃ jm, outIdx c r h N w f m = some jm := by
  intro b
  induction b with
  | zero =>
    intro jb m hm hb
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0; exact ⟨jb, hb⟩
  | succ b' ih =>
    intro jb m hm hb
    rcases eq_or_lt_of_le hm with rfl | hmb'
    · exact ⟨jb, hb⟩
    · rw [outIdx_succ_eq] at hb
      cases hhit' : hitIdx c r h N w f b' with
      | none => rw [hhit'] at hb; cases hb
      | some kb' =>
        unfold hitIdx at hhit'
        cases hout' : outIdx c r h N w f b' with
        | none => rw [hout'] at hhit'; cases hhit'
        | some jb' => exact ih (Nat.lt_succ_iff.mp hmb') hout'

noncomputable def visitConst (P : Measure F) : ℝ :=
  2048 * ((∫⁻ ω : F, dyadicSum ω ∂P).toReal + 1) ^ 2

lemma visitConst_pos (P : Measure F) : 0 < visitConst P := by
  unfold visitConst; positivity

lemma sum_prob_visitN_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {c w : ℂ} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (hwc : 2 * r ≤ dist w c) (N : ℕ) :
    (∑' n : ℕ, (P.prod P) (⋃ k : ℕ, VisitN c r h N n w k)) ≤
      ENNReal.ofReal (visitConst P * (1 + max 0 (Real.log (Real.sqrt h / r)))) := by
  let μ := P.prod P
  have hpre := hB.toIsPreBrownianReal
  set K_dyad : ℝ := (∫⁻ ω : F, dyadicSum ω ∂P).toReal + 1
  have hK_ge1 : 1 ≤ K_dyad := by dsimp [K_dyad]; linarith [ENNReal.toReal_nonneg (a := ∫⁻ ω : F, dyadicSum ω ∂P)]
  have hdyad_lt_top : (∫⁻ ω : F, dyadicSum ω ∂P) < ⊤ := lintegral_dyadicSum_lt_top hpre
  have hdyad_le : (∫⁻ ω : F, dyadicSum ω ∂P) ≤ ENNReal.ofReal K_dyad := by
    rw [← ENNReal.ofReal_toReal hdyad_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [K_dyad]; linarith)
  set A : ℝ := 256 * K_dyad ^ 2
  have hA_ge1 : 1 ≤ A := by dsimp [A]; nlinarith
  set s : ℝ := min h (r ^ 2 / A)
  have hs_pos : 0 < s := lt_min hh (by positivity)
  have hs_le_h : s ≤ h := min_le_left _ _
  have hs_le_r2 : s ≤ r ^ 2 / A := min_le_right _ _
  -- Good stay-inside event `Good := {g : Ω | ∀ v ∈ Icc 0 s, ‖X g v‖ < r / 2}` has prob `≥ 1 / 2`
  let Good : Set Ω := {g : Ω | ∀ v ∈ Set.Icc (0 : ℝ) s, ‖X g v‖ < r / 2}
  have hGood_meas : MeasurableSet Good := by
    have heq : Good = ({g : Ω | ∃ v ∈ Set.Icc (0 : ℝ) s, r / 2 ≤ ‖X g v‖})ᶜ := by
      ext g; simp [Good, not_exists, not_le]
    rw [heq]
    exact (measurableSet_exists_Icc_norm_ge hs_pos).compl
  have hGood_prob : (1 / 2 : ℝ≥0∞) ≤ μ Good := by
    have hcomp : Goodᶜ = {g : Ω | ∃ v ∈ Set.Icc (0 : ℝ) s, r / 2 ≤ ‖X g v‖} := by
      ext g
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt]
      exact exists_congr fun v => ⟨fun ⟨hv, hle⟩ => ⟨hv, hle⟩, fun ⟨hv, hle⟩ => ⟨hv, hle⟩⟩
    have hbad : μ Goodᶜ ≤ ENNReal.ofReal (1 / 2) := by
      rw [hcomp]
      set sNN : ℝ≥0 := ⟨s, hs_pos.le⟩
      have hsNN_ne : sNN ≠ 0 := fun h0 => by
        have : s = 0 := congrArg NNReal.toReal h0; linarith
      have h1 := prob_sup_norm_ge_le hpre hsNN_ne (show 0 < r / 2 by positivity)
      change μ {g : Ω | ∃ v ∈ Set.Icc (0 : ℝ) (sNN : ℝ), r / 2 ≤ ‖X g v‖} ≤ _
      have hsqrt_le : Real.sqrt (sNN : ℝ) ≤ r / (16 * K_dyad) := by
        have hsq : (sNN : ℝ) ≤ (r / (16 * K_dyad)) ^ 2 := by
          have : (r / (16 * K_dyad)) ^ 2 = r ^ 2 / A := by
            dsimp only [A]; field_simp [show K_dyad ≠ 0 by linarith]; norm_num
          rw [this]; exact hs_le_r2
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hfac_le : 4 * Real.sqrt (sNN : ℝ) / (r / 2) ≤ 1 / (2 * K_dyad) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : 4 * Real.sqrt (sNN : ℝ) * (2 * K_dyad) ≤ 4 * (r / (16 * K_dyad)) * (2 * K_dyad) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) (by positivity)
        have hsimp : 4 * (r / (16 * K_dyad)) * (2 * K_dyad) = r / 2 := by
          field_simp [show K_dyad ≠ 0 by linarith]; norm_num
        linarith
      calc μ {g : Ω | ∃ v ∈ Set.Icc (0 : ℝ) (sNN : ℝ), r / 2 ≤ ‖X g v‖}
          ≤ ENNReal.ofReal (4 * Real.sqrt (sNN : ℝ) / (r / 2)) * (∫⁻ ω : F, dyadicSum ω ∂P) := h1
        _ ≤ ENNReal.ofReal (1 / (2 * K_dyad)) * ENNReal.ofReal K_dyad :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hfac_le) hdyad_le
        _ = ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [show K_dyad ≠ 0 by linarith]
    have hsum : μ Good + μ Goodᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hGood_meas.compl, Set.union_compl_self, measure_univ]
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [h12]
    have hadd : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    by_contra hlt; push Not at hlt
    have : μ Good + μ Goodᶜ < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
      ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ _) hlt hbad
    rw [hsum, hadd] at this
    exact lt_irrefl _ this
  -- For each `n, k`, define `E_nk := VisitN c r h N n w k ∩ shiftMap2 (dyadT N k) ⁻¹' Good`
  let E : ℕ → ℕ → Set Ω := fun n k =>
    VisitN c r h N n w k ∩ shiftMap2 (dyadT N k) ⁻¹' Good
  have hE_meas : ∀ n k, MeasurableSet (E n k) := fun n k =>
    (measurableSet_visitN c r h N n w k).inter (hGood_meas.preimage (measurable_shiftMap2 _))
  -- Exact product via `measure_stop_inter_shift`
  have hE_prob : ∀ n k, μ (E n k) = μ (VisitN c r h N n w k) * μ Good := fun n k => by
    have h1 := measure_stop_inter_shift hpre (dyadT N k) (measurableSet_visitN c r h N n w k) hGood_meas
    rw [stop_visitN] at h1
    exact h1
  -- Pointwise indicator sum on `(0, 2*h)` bounded by `1_{w + X f t ∈ B(c, r)}`
  have hpointwise : ∀ f : Ω, ∀ t ∈ Set.Ioo (0 : ℝ) (2 * h),
      (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
        (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
          (fun _ => (1 : ℝ≥0∞)) t) f) ≤
      ({f' : Ω | w + X f' t ∈ Metric.ball c r}).indicator (fun _ => (1 : ℝ≥0∞)) f := by
    intro f t _
    -- At most ONE pair `(n, k)` contributes `1` to the double sum!
    have hvalid : ∀ n k : ℕ, f ∈ E n k → t ∈ Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s) →
        w + X f t ∈ Metric.ball c r := by
      intro n k ⟨hfV, hfG⟩ htI
      have hhit := hitIdx_mem_ball hfV
      have hv_mem : t - (dyadT N k : ℝ) ∈ Set.Icc (0 : ℝ) s := ⟨by linarith [htI.1], by linarith [htI.2]⟩
      have hinc : ‖X f t - X f (dyadT N k : ℝ)‖ < r / 2 := by
        have h1 := hfG (t - (dyadT N k : ℝ)) hv_mem
        rwa [X_shiftMap2 (dyadT N k) f hv_mem.1, add_sub_cancel] at h1
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖w + X f t - c‖
          = ‖(w + X f (dyadT N k : ℝ) - c) + (X f t - X f (dyadT N k : ℝ))‖ := by ring_nf
        _ ≤ ‖w + X f (dyadT N k : ℝ) - c‖ + ‖X f t - X f (dyadT N k : ℝ)‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := add_lt_add hhit hinc
        _ = r := add_halves r
    have huniq : ∀ n₁ k₁ n₂ k₂ : ℕ,
        f ∈ E n₁ k₁ → t ∈ Set.Ioo (dyadT N k₁ : ℝ) ((dyadT N k₁ : ℝ) + s) →
        f ∈ E n₂ k₂ → t ∈ Set.Ioo (dyadT N k₂ : ℝ) ((dyadT N k₂ : ℝ) + s) →
        n₁ = n₂ ∧ k₁ = k₂ := by
      intro n₁ k₁ n₂ k₂ hE1 ht1 hE2 ht2
      have hno_lt : ∀ a ka b kb : ℕ, a < b →
          f ∈ E a ka → t ∈ Set.Ioo (dyadT N ka : ℝ) ((dyadT N ka : ℝ) + s) →
          f ∈ E b kb → t ∈ Set.Ioo (dyadT N kb : ℝ) ((dyadT N kb : ℝ) + s) → False := by
        intro a ka b kb hab ⟨hVa, hGa⟩ hta ⟨hVb, _⟩ htb
        -- `outIdx (a + 1)` must be `some j` with `ka < j` and `j < kb` (since `a + 1 ≤ b`)
        have hout_a1 : ∃ j : ℕ, outIdx c r h N w f (a + 1) = some j ∧ j < kb := by
          simp only [VisitN, hitIdx, Set.mem_ofPred_eq] at hVb
          cases hb_out : outIdx c r h N w f b with
          | none => rw [hb_out] at hVb; cases hVb
          | some jb =>
            rw [hb_out, Option.bind_some, nextIdx_eq_some_iff] at hVb
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt
            · exact ⟨jb, hb_out, hVb.1⟩
            · obtain ⟨j, hj⟩ := outIdx_some_of_le (Nat.succ_le_of_lt hab) hb_out
              exact ⟨j, hj, (outIdx_strictMono_of_some hlt hj hb_out).trans hVb.1⟩
        obtain ⟨j, hj_eq, hj_lt⟩ := hout_a1
        have hka_lt_j : ka < j := hitIdx_lt_outIdx_succ hVa hj_eq
        have hj_out : 2 * r < ‖w + X f (dyadT N j : ℝ) - c‖ := by
          rw [outIdx_succ_eq, hVa, Option.bind_some, nextIdx_eq_some_iff] at hj_eq
          exact hj_eq.2.2.1
        have htj_lt : (dyadT N j : ℝ) < (dyadT N kb : ℝ) := dyadT_strictMono N hj_lt
        have htj_le : (dyadT N j : ℝ) ≤ (dyadT N ka : ℝ) + s := by linarith [hta.2, htb.1]
        have htj_ge : (dyadT N ka : ℝ) ≤ (dyadT N j : ℝ) := (dyadT_strictMono N hka_lt_j).le
        have hv_mem : (dyadT N j : ℝ) - (dyadT N ka : ℝ) ∈ Set.Icc (0 : ℝ) s :=
          ⟨by linarith, by linarith⟩
        have hinc : ‖X f (dyadT N j : ℝ) - X f (dyadT N ka : ℝ)‖ < r / 2 := by
          have h1 := hGa ((dyadT N j : ℝ) - (dyadT N ka : ℝ)) hv_mem
          rwa [X_shiftMap2 (dyadT N ka) f hv_mem.1, add_sub_cancel] at h1
        have hsmall : ‖w + X f (dyadT N j : ℝ) - c‖ < r := by
          calc ‖w + X f (dyadT N j : ℝ) - c‖
              = ‖(w + X f (dyadT N ka : ℝ) - c) + (X f (dyadT N j : ℝ) - X f (dyadT N ka : ℝ))‖ := by ring_nf
            _ ≤ ‖w + X f (dyadT N ka : ℝ) - c‖ + ‖X f (dyadT N j : ℝ) - X f (dyadT N ka : ℝ)‖ := norm_add_le _ _
            _ < r / 2 + r / 2 := add_lt_add (hitIdx_mem_ball hVa) hinc
            _ = r := add_halves r
        linarith
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exact False.elim (hno_lt n₁ k₁ n₂ k₂ hlt hE1 ht1 hE2 ht2)
      · refine ⟨rfl, ?_⟩
        have h1 : hitIdx c r h N w f n₁ = some k₁ := hE1.1
        have h2 : hitIdx c r h N w f n₁ = some k₂ := hE2.1
        rw [h1] at h2; exact Option.some.inj h2
      · exact False.elim (hno_lt n₂ k₂ n₁ k₁ hgt hE2 ht2 hE1 ht1)
    -- Now evaluate the double sum: either all terms are `0`, or exactly one term is `1` and `w + X f t ∈ B(c, r)`!
    by_cases hex : ∃ n ∈ Finset.range (dyadK h N), ∃ k ∈ Finset.range (dyadK h N),
        f ∈ E n k ∧ t ∈ Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)
    · rcases hex with ⟨n₀, hn₀, k₀, hk₀, hE0, ht0⟩
      have hmemB : f ∈ {f' : Ω | w + X f' t ∈ Metric.ball c r} := hvalid n₀ k₀ hE0 ht0
      rw [Set.indicator_of_mem hmemB]
      have hsum1 : (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
          (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
            (fun _ => (1 : ℝ≥0∞)) t) f) = 1 := by
        rw [Finset.sum_eq_single n₀]
        · rw [Finset.sum_eq_single k₀]
          · simp [Set.indicator_of_mem hE0, Set.indicator_of_mem ht0]
          · intro k _ hkne
            by_cases h1 : f ∈ E n₀ k
            · by_cases h2 : t ∈ Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)
              · exact absurd (huniq n₀ k n₀ k₀ h1 h2 hE0 ht0).2 hkne
              · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
            · simp [Set.indicator_of_notMem h1]
          · intro hnot; exact absurd hk₀ hnot
        · intro n _ hnne
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases h1 : f ∈ E n k
          · by_cases h2 : t ∈ Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)
            · exact absurd (huniq n k n₀ k₀ h1 h2 hE0 ht0).1 hnne
            · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
          · simp [Set.indicator_of_notMem h1]
        · intro hnot; exact absurd hn₀ hnot
      rw [hsum1]
    · push Not at hex
      have hzero : (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
          (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
            (fun _ => (1 : ℝ≥0∞)) t) f) = 0 := by
        refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun k hk => ?_
        by_cases h1 : f ∈ E n k
        · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem (hex n hn k hk h1)]
        · simp [Set.indicator_of_notMem h1]
      rw [hzero]; exact zero_le
  -- Integrate `hpointwise` over `(0, 2*h) × Ω` using Tonelli (`lintegral_lintegral_swap`)!
  have hm_ind : Measurable (fun ft : Ω × ℝ =>
      ({f' : Ω | w + X f' ft.2 ∈ Metric.ball c r}).indicator (fun _ => (1 : ℝ≥0∞)) ft.1) := by
    have hm_set : MeasurableSet {ft : Ω × ℝ | w + X ft.1 ft.2 ∈ Metric.ball c r} := by
      have hm_eval : Measurable (fun ft : Ω × ℝ => w + X ft.1 ft.2) := by
        have h1 : Measurable (fun p : F × ℝ => p.1 p.2.toNNReal) :=
          (Continuous.measurable (continuous_eval : Continuous fun q : F × ℝ≥0 => q.1 q.2)).comp
            (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
        have hm1 : Measurable (fun ft : Ω × ℝ => ft.1.1 ft.2.toNNReal) :=
          h1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        have hm2 : Measurable (fun ft : Ω × ℝ => ft.1.2 ft.2.toNNReal) :=
          h1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        exact measurable_const.add ((Complex.measurable_ofReal.comp hm1).add
          ((Complex.measurable_ofReal.comp hm2).mul measurable_const))
      exact Metric.isOpen_ball.measurableSet.preimage hm_eval
    have heq : (fun ft : Ω × ℝ =>
        ({f' : Ω | w + X f' ft.2 ∈ Metric.ball c r}).indicator (fun _ => (1 : ℝ≥0∞)) ft.1) =
        {ft : Ω × ℝ | w + X ft.1 ft.2 ∈ Metric.ball c r}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext ⟨f, t⟩; by_cases h1 : w + X f t ∈ Metric.ball c r <;> simp [Set.indicator]
    rw [heq]
    exact measurable_const.indicator hm_set
  have hlint_fsum : ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) (S : Finset ℕ)
      (g : ℕ → α → ℝ≥0∞), (∀ i ∈ S, Measurable (g i)) →
      (∫⁻ a, ∑ i ∈ S, g i a ∂ν) = ∑ i ∈ S, ∫⁻ a, g i a ∂ν := by
    classical
    intro α _ ν S g hg
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      rw [lintegral_add_left (hg i (Finset.mem_insert_self i S)),
        ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]
  have hLHS_le_RHS :
      (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
        μ (E n k) * ENNReal.ofReal s) ≤
      (∫⁻ t in Set.Ioo (0 : ℝ) (2 * h), μ {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume) := by
    have hterm_eq : ∀ n ∈ Finset.range (dyadK h N), ∀ k ∈ Finset.range (dyadK h N),
        μ (E n k) * ENNReal.ofReal s =
        ∫⁻ f, ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
          (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
            (fun _ => (1 : ℝ≥0∞)) t) f ∂volume ∂μ := by
      intro n _ k hk
      have hk_lt : (dyadT N k : ℝ) < h := dyadT_lt_iff.mpr (Finset.mem_range.mp hk)
      have hsub : Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s) ⊆ Set.Ioo (0 : ℝ) (2 * h) :=
        fun t ht => ⟨lt_of_le_of_lt (dyadT N k).coe_nonneg ht.1, by linarith [ht.2, hk_lt, hs_le_h]⟩
      have hinner : ∀ f : Ω, (∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
          (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
            (fun _ => (1 : ℝ≥0∞)) t) f ∂volume) =
          (E n k).indicator (fun _ => ENNReal.ofReal s) f := fun f => by
        by_cases hf : f ∈ E n k
        · simp only [Set.indicator_of_mem hf]
          rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            Set.inter_eq_left.mpr hsub, setLIntegral_const, one_mul, Real.volume_Ioo, add_sub_cancel_left]
        · simp [Set.indicator_of_notMem hf]
      simp_rw [hinner]
      rw [lintegral_indicator (hE_meas n k), setLIntegral_const, mul_comm]
    have hm_inner : ∀ n k, Measurable (fun f : Ω => ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
        (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
          (fun _ => (1 : ℝ≥0∞)) t) f ∂volume) := fun n k => by
      have hm_pair : Measurable (fun ft : Ω × ℝ =>
          (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
            (fun _ => (1 : ℝ≥0∞)) ft.2) ft.1) := by
        have heq : (fun ft : Ω × ℝ =>
            (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
              (fun _ => (1 : ℝ≥0∞)) ft.2) ft.1) =
            ((E n k) ×ˢ Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator (fun _ => 1) := by
          ext ⟨f, t⟩
          by_cases h1 : f ∈ E n k <;> by_cases h2 : t ∈ Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s) <;>
            simp [Set.indicator, h1, h2]
        rw [heq]
        exact measurable_const.indicator ((hE_meas n k).prod measurableSet_Ioo)
      exact hm_pair.lintegral_prod_right'
    have hsum_swap :
        (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
          ∫⁻ f, ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
            (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
              (fun _ => (1 : ℝ≥0∞)) t) f ∂volume ∂μ) =
        ∫⁻ f, ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
          (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
            (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
              (fun _ => (1 : ℝ≥0∞)) t) f) ∂volume ∂μ := by
      have h1 : ∀ n, (∑ k ∈ Finset.range (dyadK h N),
          ∫⁻ f, ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
            (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
              (fun _ => (1 : ℝ≥0∞)) t) f ∂volume ∂μ) =
          ∫⁻ f, ∑ k ∈ Finset.range (dyadK h N), ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
            (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
              (fun _ => (1 : ℝ≥0∞)) t) f ∂volume ∂μ :=
        fun n => (hlint_fsum (α := Ω) μ _ _ fun k _ => hm_inner n k).symm
      simp_rw [h1]
      rw [← hlint_fsum (α := Ω) μ _ _ fun n _ => Finset.measurable_sum _ fun k _ => hm_inner n k]
      refine lintegral_congr fun f => ?_
      have h2 : ∀ n, (∑ k ∈ Finset.range (dyadK h N), ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
          (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
            (fun _ => (1 : ℝ≥0∞)) t) f ∂volume) =
          ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h), ∑ k ∈ Finset.range (dyadK h N),
            (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
              (fun _ => (1 : ℝ≥0∞)) t) f ∂volume := fun n =>
        (hlint_fsum (α := ℝ) _ _ _ fun k _ => by
          by_cases hf : f ∈ E n k
          · simp only [Set.indicator_of_mem hf]; exact measurable_const.indicator measurableSet_Ioo
          · simp only [Set.indicator_of_notMem hf]; exact measurable_const).symm
      simp_rw [h2]
      exact (hlint_fsum (α := ℝ) _ _ _ fun n _ => Finset.measurable_sum _ fun k _ => by
        by_cases hf : f ∈ E n k
        · simp only [Set.indicator_of_mem hf]; exact measurable_const.indicator measurableSet_Ioo
        · simp only [Set.indicator_of_notMem hf]; exact measurable_const).symm
    calc (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N), μ (E n k) * ENNReal.ofReal s)
        = ∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
            ∫⁻ f, ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
              (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
                (fun _ => (1 : ℝ≥0∞)) t) f ∂volume ∂μ := by
            refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => hterm_eq n hn k hk
      _ = ∫⁻ f, ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
            (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
              (E n k).indicator (fun _ => (Set.Ioo (dyadT N k : ℝ) ((dyadT N k : ℝ) + s)).indicator
                (fun _ => (1 : ℝ≥0∞)) t) f) ∂volume ∂μ := hsum_swap
      _ ≤ ∫⁻ f, ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h),
            ({f' : Ω | w + X f' t ∈ Metric.ball c r}).indicator (fun _ => (1 : ℝ≥0∞)) f ∂volume ∂μ := by
            refine lintegral_mono fun f => setLIntegral_mono' measurableSet_Ioo fun t ht =>
              hpointwise f t ht
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h), ∫⁻ f,
            ({f' : Ω | w + X f' t ∈ Metric.ball c r}).indicator (fun _ => (1 : ℝ≥0∞)) f ∂μ ∂volume := by
            exact lintegral_lintegral_swap hm_ind.aemeasurable
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) (2 * h), μ {f : Ω | w + X f t ∈ Metric.ball c r} ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
            have hm_slice : MeasurableSet {f : Ω | w + X f t ∈ Metric.ball c r} :=
              Metric.isOpen_ball.measurableSet.preimage (measurable_const.add (measurable_X_eval t))
            rw [lintegral_indicator hm_slice, setLIntegral_const, one_mul]
  -- Convert `∑' n, μ (⋃ k, VisitN ...)` to the finite double sum!
  have htsum_eq : (∑' n : ℕ, μ (⋃ k : ℕ, VisitN c r h N n w k)) =
      ∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N), μ (VisitN c r h N n w k) := by
    rw [tsum_eq_sum (s := Finset.range (dyadK h N))]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [measure_iUnion (disj_visitN c r h N n w) (measurableSet_visitN c r h N n w)]
      rw [tsum_eq_sum (s := Finset.range (dyadK h N))]
      intro k hk
      have hge : dyadK h N ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      have hemp : VisitN c r h N n w k = ∅ := by
        ext f; simp only [VisitN, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h1; exact not_le_of_gt (hitIdx_lt_dyadK h1) hge
      rw [hemp, measure_empty]
    · intro n hn
      have hge : dyadK h N ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
      have hemp : (⋃ k : ℕ, VisitN c r h N n w k) = ∅ := by
        ext f; simp only [Set.mem_iUnion, VisitN, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro k h1; rw [hitIdx_none_of_ge hge] at h1; cases h1
      rw [hemp, measure_empty]
  -- Multiply `∑ μ(VisitN)` by `(1/2) * s` and cancel!
  have hmul_le : (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
        μ (VisitN c r h N n w k)) * (ENNReal.ofReal (s / 2)) ≤
      ENNReal.ofReal (s * (4 * A * (1 + max 0 (Real.log (Real.sqrt h / r))))) := by
    have hstep1 : (∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
          μ (VisitN c r h N n w k)) * ENNReal.ofReal (s / 2) ≤
        ∑ n ∈ Finset.range (dyadK h N), ∑ k ∈ Finset.range (dyadK h N),
          μ (E n k) * ENNReal.ofReal s := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hE_prob n k]
      have hhalf : ENNReal.ofReal (s / 2) = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal s := by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [hhalf, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGood_prob zero_le) zero_le
    exact hstep1.trans (hLHS_le_RHS.trans (lintegral_ball_time_le_gen hpre hh hr hA_ge1 hwc))
  rw [htsum_eq]
  have hs2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (s / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  have hs2_ne0 : ENNReal.ofReal (s / 2) ≠ 0 := hs2_pos.ne'
  have hs2_top : ENNReal.ofReal (s / 2) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_le_mul_iff_left hs2_ne0 hs2_top]
  refine hmul_le.trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (visitConst_pos P).le (by linarith [le_max_left 0 (Real.log (Real.sqrt h / r))]))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnn : 0 ≤ max 0 (Real.log (Real.sqrt h / r)) := le_max_left _ _
  have hvc : visitConst P = 8 * A := by dsimp [visitConst, A, K_dyad]; ring
  rw [hvc]
  have hEq : 8 * A * (1 + max 0 (Real.log (Real.sqrt h / r))) * (s / 2) =
      s * (4 * A * (1 + max 0 (Real.log (Real.sqrt h / r)))) := by ring
  linarith

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsBallVisits
