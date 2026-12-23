import Mathlib
import Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound
import Conjectures.CaccettaHaggkvist.ReturningWalkMidGirthOrderBound

/-!
# Bipartite Projection, Thin Layers, and Girth Ten

Formalization of the small-girth bounds (`m ∈ {1, 2, 3, 5}`), two-step one-part projection
(`lem:proj`), and thin-layer rigidity (`lem:thin`) for weighted bipartite digraphs,
following Seymour-Spirkl (Combinatorica) and Ai, Gutin, Hao, Liu (arXiv:2612.37087,
Sections 4 and 5), consuming the general-girth order bounds from
`Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound` and
`Conjectures.CaccettaHaggkvist.ReturningWalkMidGirthOrderBound`.
-/

namespace BipartiteGirth10

open scoped BigOperators Classical
open Finset

private noncomputable def Tval (m : ℕ) : ℝ :=
  match m with
  | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
  | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
  | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
  | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
  | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
  | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
  | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
  | _ => 17 / 20 * (m : ℝ)

private noncomputable def Out {V : Type} [Fintype V] (A : V → V → Prop) (v : V) : Finset V :=
  Finset.univ.filter (A v)

private def Walk {V : Type} (A : V → V → Prop) (k : ℕ) (u v : V) : Prop :=
  ∃ w : ℕ → V, w 0 = u ∧ w k = v ∧ ∀ j < k, A (w j) (w (j + 1))

private def Cycle {V : Type} (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private noncomputable def Ball {V : Type} [Fintype V] (A : V → V → Prop) (k : ℕ) (x : V) :
    Finset V :=
  Finset.univ.filter (fun u => u ≠ x ∧ ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk A j x u)

private noncomputable def Layer {V : Type} [Fintype V] (A : V → V → Prop) (k : ℕ) (x : V) :
    Finset V :=
  Ball A k x \ Ball A (k - 1) x

private noncomputable def OddCount {V : Type} [Fintype V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (i : ℕ) (x : V) : ℝ :=
  ∑ u ∈ (Ball A (2 * i - 1) x).filter (fun u => f u ≠ f x), μ u

private noncomputable def EvenCount {V : Type} [Fintype V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (i : ℕ) (x : V) : ℝ :=
  ∑ u ∈ (Ball A (2 * i) x).filter (fun u => f u = f x), μ u

private def ProperSubgraphBound {V : Type} [Fintype V] (A : V → V → Prop) (m : ℕ) : Prop :=
  ∀ (F : Finset V), F.Nonempty → F ≠ Finset.univ →
    ∀ ν : V → ℝ, (∀ v ∈ F, 0 < ν v) →
      (∀ v ∈ F, 1 ≤ ∑ u ∈ Out A v ∩ F, ν u) →
      (2 * m : ℝ) ≤ ∑ v ∈ F, ν v

/-! ### Section 1: Basic graph, walk, cycle, and pair-counting lemmas -/

private lemma walk_trans {V : Type} {A : V → V → Prop} {k₁ k₂ : ℕ} {u v w : V}
    (h₁ : Walk A k₁ u v) (h₂ : Walk A k₂ v w) : Walk A (k₁ + k₂) u w := by
  rcases h₁ with ⟨p, hp0, hpk, hpa⟩
  rcases h₂ with ⟨q, hq0, hqk, hqa⟩
  refine ⟨fun j => if j ≤ k₁ then p j else q (j - k₁), ?_, ?_, ?_⟩
  · simp [hp0]
  · by_cases h2 : k₂ = 0
    · subst h2
      simp [hpk, hq0.symm.trans hqk]
    · have hgt : ¬ k₁ + k₂ ≤ k₁ := by omega
      simp [hgt, hqk]
  · intro j hj
    by_cases hlt : j < k₁
    · have h1 : j ≤ k₁ := Nat.le_of_lt hlt
      have h2 : j + 1 ≤ k₁ := hlt
      simp only [h1, h2, ↓reduceIte]
      exact hpa j hlt
    · by_cases heq : j = k₁
      · subst heq
        have h2 : ¬ j + 1 ≤ j := by omega
        simp only [le_refl, h2, ↓reduceIte]
        have hsub : j + 1 - j = 1 := by omega
        rw [hsub, hpk, ← hq0]
        exact hqa 0 (by omega)
      · have h1 : ¬ j ≤ k₁ := by omega
        have h2 : ¬ j + 1 ≤ k₁ := by omega
        simp only [h1, h2, ↓reduceIte]
        have hsub : j + 1 - k₁ = (j - k₁) + 1 := by omega
        rw [hsub]
        exact hqa (j - k₁) (by omega)

private lemma walk_one {V : Type} {A : V → V → Prop} {u v : V} (h : A u v) :
    Walk A 1 u v := by
  refine ⟨fun j => if j = 0 then u else v, by simp, by simp, ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst this
  simpa

private lemma no_closed_walk {V : Type} {A : V → V → Prop} {g : ℕ}
    (hirr : ∀ v, ¬ A v v) (hcyc : ∀ k, 2 ≤ k → k < g → ¬ Cycle A k) :
    ∀ l, 1 ≤ l → l < g → ∀ x, ¬ Walk A l x x := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro hl1 hlg x ⟨w, hw0, hwl, hwa⟩
    by_cases h1 : l = 1
    · subst h1
      have := hwa 0 (by omega)
      rw [hw0, hwl] at this
      exact hirr x this
    · have hl2 : 2 ≤ l := by omega
      by_cases hinj : Function.Injective (fun i : Fin l => w i.val)
      · apply hcyc l hl2 hlg
        refine ⟨fun i : Fin l => w i.val, hinj, ?_⟩
        intro i
        by_cases hlast : i.val + 1 < l
        · have hmod : (i.val + 1) % l = i.val + 1 := Nat.mod_eq_of_lt hlast
          simp only [hmod]
          exact hwa i.val i.isLt
        · have heq : i.val + 1 = l := by omega
          have hmod : (i.val + 1) % l = 0 := by rw [heq, Nat.mod_self]
          simp only [hmod, hw0]
          have := hwa i.val i.isLt
          rwa [heq, hwl] at this
      · rw [Function.Injective] at hinj
        push Not at hinj
        rcases hinj with ⟨i, j, hij_eq, hij_ne⟩
        have hval_ne : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hlt
        · apply ih (j.val - i.val) (by omega) (by omega) (by omega) (w i.val)
          refine ⟨fun t => w (i.val + t), by simp, ?_, ?_⟩
          · dsimp only
            have : i.val + (j.val - i.val) = j.val := by omega
            rw [this, ← hij_eq]
          · intro t ht
            dsimp only
            have hadd : i.val + (t + 1) = (i.val + t) + 1 := by omega
            rw [hadd]
            exact hwa (i.val + t) (by omega)
        · apply ih (i.val - j.val) (by omega) (by omega) (by omega) (w j.val)
          refine ⟨fun t => w (j.val + t), by simp, ?_, ?_⟩
          · dsimp only
            have : j.val + (i.val - j.val) = i.val := by omega
            rw [this, hij_eq]
          · intro t ht
            dsimp only
            have hadd : j.val + (t + 1) = (j.val + t) + 1 := by omega
            rw [hadd]
            exact hwa (j.val + t) (by omega)

private lemma walk_parity {V : Type} {A : V → V → Prop} {f : V → Bool}
    (hbip : ∀ u v, A u v → f u ≠ f v) :
    ∀ k u v, Walk A k u v → (f v = f u ↔ k % 2 = 0) := by
  intro k
  induction k with
  | zero =>
    intro u v ⟨w, hw0, hwk, _⟩
    have : u = v := hw0.symm.trans hwk
    subst this
    simp
  | succ k ih =>
    intro u v ⟨w, hw0, hwk, hwa⟩
    have hprev : Walk A k u (w k) :=
      ⟨w, hw0, rfl, fun j hj => hwa j (Nat.lt_succ_of_lt hj)⟩
    have hih := ih u (w k) hprev
    have hstep : f (w k) ≠ f v := by
      have := hbip (w k) (w (k + 1)) (hwa k (Nat.lt_succ_self k))
      rwa [hwk] at this
    cases hfu : f u <;> cases hfw : f (w k) <;> cases hfv : f v <;> simp_all <;> omega

private lemma mem_ball_iff {V : Type} [Fintype V] {A : V → V → Prop} {k : ℕ} {x u : V} :
    u ∈ Ball A k x ↔ u ≠ x ∧ ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk A j x u := by
  simp [Ball]

private lemma ball_zero {V : Type} [Fintype V] (A : V → V → Prop) (x : V) :
    Ball A 0 x = ∅ := by
  ext u
  simp only [mem_ball_iff, notMem_empty, iff_false]
  rintro ⟨_, j, hj1, hj0, _⟩
  omega

private lemma ball_mono {V : Type} [Fintype V] {A : V → V → Prop} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (x : V) : Ball A k₁ x ⊆ Ball A k₂ x := by
  intro u hu
  rw [mem_ball_iff] at hu ⊢
  rcases hu with ⟨hne, j, hj1, hjk, hw⟩
  exact ⟨hne, j, hj1, le_trans hjk h, hw⟩

private lemma ball_one_eq_out {V : Type} [Fintype V] {A : V → V → Prop}
    (hirr : ∀ v, ¬ A v v) (x : V) : Ball A 1 x = Out A x := by
  ext u
  simp only [mem_ball_iff, Out, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, j, hj1, hjle, hw⟩
    have hj : j = 1 := by omega
    subst hj
    rcases hw with ⟨w, hw0, hw1, hwa⟩
    have := hwa 0 (by omega)
    rwa [hw0, hw1] at this
  · intro hau
    refine ⟨fun h => hirr x (h ▸ hau), 1, le_rfl, le_rfl, walk_one hau⟩

private lemma mem_layer_walk {V : Type} [Fintype V] {A : V → V → Prop} {k : ℕ} {x u : V}
    (hu : u ∈ Layer A k x) : u ≠ x ∧ Walk A k x u := by
  rw [Layer, mem_sdiff, mem_ball_iff, mem_ball_iff] at hu
  rcases hu with ⟨⟨hne, j, hj1, hjk, hw⟩, hnot⟩
  have hjeq : j = k := by
    by_contra hne_jk
    apply hnot
    exact ⟨hne, j, hj1, by omega, hw⟩
  subst hjeq
  exact ⟨hne, hw⟩

private lemma layer_parity_odd {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    (hbip : ∀ u v, A u v → f u ≠ f v) {k : ℕ} (hk : k % 2 = 1) {x u : V}
    (hu : u ∈ Layer A k x) : f u ≠ f x := by
  have ⟨_, hw⟩ := mem_layer_walk hu
  intro heq
  have := (walk_parity hbip k x u hw).mp heq
  omega

private lemma layer_parity_even {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    (hbip : ∀ u v, A u v → f u ≠ f v) {k : ℕ} (hk : k % 2 = 0) {x u : V}
    (hu : u ∈ Layer A k x) : f u = f x := by
  have ⟨_, hw⟩ := mem_layer_walk hu
  exact (walk_parity hbip k x u hw).mpr hk

private lemma ball_filter_odd_succ {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    (hbip : ∀ u v, A u v → f u ≠ f v) (i : ℕ) (x : V) :
    (Ball A (2 * i) x).filter (fun u => f u ≠ f x) =
      (Ball A (2 * i - 1) x).filter (fun u => f u ≠ f x) := by
  ext u
  simp only [mem_filter, mem_ball_iff]
  constructor
  · rintro ⟨⟨hne, j, hj1, hjle, hw⟩, hne_f⟩
    have hmod : j % 2 ≠ 0 := fun h0 => hne_f ((walk_parity hbip j x u hw).mpr h0)
    exact ⟨⟨hne, j, hj1, by omega, hw⟩, hne_f⟩
  · rintro ⟨⟨hne, j, hj1, hjle, hw⟩, hne_f⟩
    exact ⟨⟨hne, j, hj1, by omega, hw⟩, hne_f⟩

private lemma ball_filter_even_succ {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    (hbip : ∀ u v, A u v → f u ≠ f v) (i : ℕ) (x : V) :
    (Ball A (2 * i + 1) x).filter (fun u => f u = f x) =
      (Ball A (2 * i) x).filter (fun u => f u = f x) := by
  ext u
  simp only [mem_filter, mem_ball_iff]
  constructor
  · rintro ⟨⟨hne, j, hj1, hjle, hw⟩, heq_f⟩
    have hmod : j % 2 = 0 := (walk_parity hbip j x u hw).mp heq_f
    exact ⟨⟨hne, j, hj1, by omega, hw⟩, heq_f⟩
  · rintro ⟨⟨hne, j, hj1, hjle, hw⟩, heq_f⟩
    exact ⟨⟨hne, j, hj1, by omega, hw⟩, heq_f⟩

private lemma oddCount_step {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    (hbip : ∀ u v, A u v → f u ≠ f v) (μ : V → ℝ) {i : ℕ} (hi : 1 ≤ i) (x : V) :
    OddCount A f μ i x = OddCount A f μ (i - 1) x + ∑ u ∈ Layer A (2 * i - 1) x, μ u := by
  have h1 : (Ball A (2 * i - 1) x).filter (fun u => f u ≠ f x) =
      (Ball A (2 * (i - 1)) x).filter (fun u => f u ≠ f x) ∪ Layer A (2 * i - 1) x := by
    ext u
    simp only [mem_filter, mem_union, Layer, mem_sdiff]
    have hsub : 2 * i - 1 - 1 = 2 * (i - 1) := by omega
    rw [hsub]
    constructor
    · rintro ⟨hu, hf⟩
      by_cases hprev : u ∈ Ball A (2 * (i - 1)) x
      · exact Or.inl ⟨hprev, hf⟩
      · exact Or.inr ⟨hu, hprev⟩
    · rintro (⟨hprev, hf⟩ | ⟨hu, hnot⟩)
      · exact ⟨ball_mono (by omega) x hprev, hf⟩
      · refine ⟨hu, layer_parity_odd hbip (k := 2 * i - 1) (by omega) ?_⟩
        rw [Layer, hsub, mem_sdiff]
        exact ⟨hu, hnot⟩
  have hdisj : Disjoint ((Ball A (2 * (i - 1)) x).filter (fun u => f u ≠ f x))
      (Layer A (2 * i - 1) x) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [mem_filter] at hu1
    rw [Layer, mem_sdiff] at hu2
    have hsub : 2 * i - 1 - 1 = 2 * (i - 1) := by omega
    rw [hsub] at hu2
    exact hu2.2 hu1.1
  have h2 := ball_filter_odd_succ hbip (i - 1) x
  simp only [OddCount]
  rw [h1, Finset.sum_union hdisj, h2]

private lemma evenCount_step {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    (hbip : ∀ u v, A u v → f u ≠ f v) (μ : V → ℝ) {i : ℕ} (hi : 1 ≤ i) (x : V) :
    EvenCount A f μ i x = EvenCount A f μ (i - 1) x + ∑ u ∈ Layer A (2 * i) x, μ u := by
  have h1 : (Ball A (2 * i) x).filter (fun u => f u = f x) =
      (Ball A (2 * i - 1) x).filter (fun u => f u = f x) ∪ Layer A (2 * i) x := by
    ext u
    simp only [mem_filter, mem_union, Layer, mem_sdiff]
    constructor
    · rintro ⟨hu, hf⟩
      by_cases hprev : u ∈ Ball A (2 * i - 1) x
      · exact Or.inl ⟨hprev, hf⟩
      · exact Or.inr ⟨hu, hprev⟩
    · rintro (⟨hprev, hf⟩ | ⟨hu, hnot⟩)
      · exact ⟨ball_mono (by omega) x hprev, hf⟩
      · refine ⟨hu, layer_parity_even hbip (k := 2 * i) (by omega) ?_⟩
        rw [Layer, mem_sdiff]
        exact ⟨hu, hnot⟩
  have hdisj : Disjoint ((Ball A (2 * i - 1) x).filter (fun u => f u = f x))
      (Layer A (2 * i) x) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [mem_filter] at hu1
    rw [Layer, mem_sdiff] at hu2
    exact hu2.2 hu1.1
  have h2 : (Ball A (2 * i - 1) x).filter (fun u => f u = f x) =
      (Ball A (2 * (i - 1)) x).filter (fun u => f u = f x) := by
    have : 2 * i - 1 = 2 * (i - 1) + 1 := by omega
    rw [this]
    exact ball_filter_even_succ hbip (i - 1) x
  simp only [EvenCount]
  rw [h1, Finset.sum_union hdisj, h2]

private lemma oddCount_zero {V : Type} [Fintype V] (A : V → V → Prop) (f : V → Bool)
    (μ : V → ℝ) (x : V) : OddCount A f μ 0 x = 0 := by
  simp [OddCount, ball_zero]

private lemma evenCount_zero {V : Type} [Fintype V] (A : V → V → Prop) (f : V → Bool)
    (μ : V → ℝ) (x : V) : EvenCount A f μ 0 x = 0 := by
  simp [EvenCount, ball_zero]

private lemma oddCount_one {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    (hirr : ∀ v, ¬ A v v) (hbip : ∀ u v, A u v → f u ≠ f v) (μ : V → ℝ) (x : V) :
    OddCount A f μ 1 x = ∑ u ∈ Out A x, μ u := by
  have h := oddCount_step hbip μ (i := 1) le_rfl x
  rw [oddCount_zero, zero_add] at h
  have hL : Layer A (2 * 1 - 1) x = Out A x := by
    rw [Layer]
    simp only [Nat.mul_one, Nat.sub_self, ball_zero, sdiff_empty]
    exact ball_one_eq_out hirr x
  rwa [hL] at h

private lemma oddCount_mono {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    {μ : V → ℝ} (hpos : ∀ v, 0 < μ v) {i j : ℕ} (hij : i ≤ j) (x : V) :
    OddCount A f μ i x ≤ OddCount A f μ j x := by
  simp only [OddCount]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    rw [mem_filter] at hu ⊢
    exact ⟨ball_mono (by omega) x hu.1, hu.2⟩
  · intro u _ _
    exact le_of_lt (hpos u)

private lemma evenCount_mono {V : Type} [Fintype V] {A : V → V → Prop} {f : V → Bool}
    {μ : V → ℝ} (hpos : ∀ v, 0 < μ v) {i j : ℕ} (hij : i ≤ j) (x : V) :
    EvenCount A f μ i x ≤ EvenCount A f μ j x := by
  simp only [EvenCount]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    rw [mem_filter] at hu ⊢
    exact ⟨ball_mono (by omega) x hu.1, hu.2⟩
  · intro u _ _
    exact le_of_lt (hpos u)

private lemma walk_not_rev {V : Type} [Fintype V] {A : V → V → Prop} {g : ℕ}
    (hirr : ∀ v, ¬ A v v) (hcyc : ∀ k, 2 ≤ k → k < g → ¬ Cycle A k)
    {i j : ℕ} (hij : i + j < g) {x y : V} (hy : y ∈ Ball A i x) :
    x ∉ Ball A j y := by
  intro hx
  rw [mem_ball_iff] at hy hx
  rcases hy with ⟨_, a, ha1, hai, hwa⟩
  rcases hx with ⟨_, b, hb1, hbj, hwb⟩
  exact no_closed_walk hirr hcyc (a + b) (by omega) (by omega) x (walk_trans hwa hwb)

private lemma out_subset_ball_succ {V : Type} [Fintype V] {A : V → V → Prop} {g : ℕ}
    (hirr : ∀ v, ¬ A v v) (hcyc : ∀ k, 2 ≤ k → k < g → ¬ Cycle A k)
    {k : ℕ} (hk : k + 1 < g) {x y : V} (hy : y ∈ Ball A k x ∨ y = x) :
    Out A y ⊆ Ball A (k + 1) x := by
  intro w hw
  simp only [Out, mem_filter, mem_univ, true_and] at hw
  rw [mem_ball_iff]
  rcases hy with hy | rfl
  · rw [mem_ball_iff] at hy
    rcases hy with ⟨_, j, hj1, hjk, hwj⟩
    have hwalk : Walk A (j + 1) x w := walk_trans hwj (walk_one hw)
    refine ⟨fun heq => no_closed_walk hirr hcyc (j + 1) (by omega) (by omega) x (heq ▸ hwalk),
      j + 1, by omega, by omega, hwalk⟩
  · refine ⟨fun heq => hirr y (heq ▸ hw), 1, le_rfl, by omega, walk_one hw⟩

private lemma pair_count {V : Type} [Fintype V] {A : V → V → Prop} {g : ℕ}
    (hirr : ∀ v, ¬ A v v) (hcyc : ∀ k, 2 ≤ k → k < g → ¬ Cycle A k)
    {μ : V → ℝ} (hpos : ∀ v, 0 ≤ μ v)
    (S S' : Finset V) {i j : ℕ} (hij : i + j < g) :
    (∑ x ∈ S, μ x * ∑ y ∈ Ball A i x ∩ S', μ y) +
      (∑ y ∈ S', μ y * ∑ x ∈ Ball A j y ∩ S, μ x) ≤
      (∑ x ∈ S, μ x) * (∑ y ∈ S', μ y) := by
  have h1 : ∑ x ∈ S, μ x * ∑ y ∈ Ball A i x ∩ S', μ y =
      ∑ x ∈ S, ∑ y ∈ S', if y ∈ Ball A i x then μ x * μ y else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [and_comm]
  have h2 : ∑ y ∈ S', μ y * ∑ x ∈ Ball A j y ∩ S, μ x =
      ∑ x ∈ S, ∑ y ∈ S', if x ∈ Ball A j y then μ x * μ y else 0 := by
    have htmp : ∑ y ∈ S', μ y * ∑ x ∈ Ball A j y ∩ S, μ x =
        ∑ y ∈ S', ∑ x ∈ S, if x ∈ Ball A j y then μ x * μ y else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun x _ => mul_comm _ _
      ext x
      simp [and_comm]
    rw [htmp, Finset.sum_comm]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hmul : 0 ≤ μ x * μ y := mul_nonneg (hpos x) (hpos y)
  by_cases hy : y ∈ Ball A i x
  · have hx : x ∉ Ball A j y := walk_not_rev hirr hcyc hij hy
    simp [hy, hx]
  · by_cases hx : x ∈ Ball A j y
    · simp [hy, hx]
    · simp [hy, hx, hmul]

private lemma weighted_cauchy_schwarz {V : Type} (S : Finset V) (μ g : V → ℝ)
    (hpos : ∀ v ∈ S, 0 ≤ μ v) :
    (∑ v ∈ S, μ v * g v) ^ 2 ≤ (∑ v ∈ S, μ v) * (∑ v ∈ S, μ v * g v ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun v => Real.sqrt (μ v))
    (fun v => Real.sqrt (μ v) * g v)
  have h1 : ∑ v ∈ S, Real.sqrt (μ v) * (Real.sqrt (μ v) * g v) = ∑ v ∈ S, μ v * g v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hpos v hv)]
  have h2 : ∑ v ∈ S, Real.sqrt (μ v) ^ 2 = ∑ v ∈ S, μ v := by
    refine Finset.sum_congr rfl fun v hv => Real.sq_sqrt (hpos v hv)
  have h3 : ∑ v ∈ S, (Real.sqrt (μ v) * g v) ^ 2 = ∑ v ∈ S, μ v * g v ^ 2 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [mul_pow, Real.sq_sqrt (hpos v hv)]
  rw [h1, h2, h3] at h
  exact h

/-! ### Section 2: General-girth order bound wrapper and Conjunct 2 (Two-Step Projection) -/

private lemma general_order_bound {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (μ : V → ℝ) (σ : ℝ) (m : ℕ)
    (hirr : ∀ i, ¬ A i i) (hpos : ∀ v, 0 < μ v) (hσ : 0 < σ)
    (hout : ∀ v, σ ≤ ∑ u ∈ Out A v, μ u) (hm : 4 ≤ m)
    (hcyc : ∀ k, 2 ≤ k → k < m → ¬ Cycle A k) :
    Tval m * σ ≤ ∑ v : V, μ v := by
  by_cases hmid : 6 ≤ m ∧ m ≤ 16
  · exact Conjectures.CaccettaHaggkvist.ReturningWalkMidGirthOrderBound V A μ σ m
      hirr hpos hσ hout hmid.1 hmid.2 hcyc
  · have hm' : m = 4 ∨ m = 5 ∨ 17 ≤ m := by omega
    exact Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound.2.2 V A μ σ m
      hirr hpos hσ hout hm' hcyc

private lemma bipartite_projection {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (F : Finset V) (b : Bool) (σ : ℝ) (m : ℕ)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hσ : 0 < σ) (hm : 4 ≤ m)
    (hcyc : ∀ k, 2 ≤ k → k < 2 * m → ¬ Cycle A k)
    (hne : (F ∩ Finset.univ.filter (fun v => f v = b)).Nonempty)
    (hstep : ∀ x ∈ F ∩ Finset.univ.filter (fun v => f v = b),
      ∃ y ∈ F, A x y ∧ σ ≤ ∑ z ∈ Out A y ∩ F, μ z) :
    Tval m * σ ≤ ∑ v ∈ F ∩ Finset.univ.filter (fun v => f v = b), μ v := by
  let U : Finset V := Finset.univ.filter (fun v => f v = b)
  let FU : Finset V := F ∩ U
  let W := { v : V // v ∈ FU }
  have : Nonempty W := let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩
  let φ : W → V := fun x => Classical.choose (hstep x.1 x.2)
  have hφ_arc : ∀ x : W, A x.1 (φ x) := fun x => (Classical.choose_spec (hstep x.1 x.2)).2.1
  have hφ_mass : ∀ x : W, σ ≤ ∑ z ∈ Out A (φ x) ∩ F, μ z :=
    fun x => (Classical.choose_spec (hstep x.1 x.2)).2.2
  let P : W → W → Prop := fun x x' => A (φ x) x'.1
  let μW : W → ℝ := fun x => μ x.1
  have hP_irr : ∀ x : W, ¬ P x x := by
    intro x hxx
    have hw : Walk A 2 x.1 x.1 := walk_trans (walk_one (hφ_arc x)) (walk_one hxx)
    exact no_closed_walk hirr hcyc 2 (by omega) (by omega) x.1 hw
  have hP_out : ∀ x : W, σ ≤ ∑ x' ∈ Out P x, μW x' := by
    intro x
    have hsum : ∑ x' ∈ Out P x, μW x' = ∑ z ∈ Out A (φ x) ∩ F, μ z := by
      refine Finset.sum_nbij (fun x' : W => x'.1) ?_ ?_ ?_ ?_
      · intro x' hx'
        simp only [Out, P, mem_filter, mem_univ, true_and, mem_inter] at hx' ⊢
        exact ⟨hx', (mem_inter.mp x'.2).1⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro z hz
        simp only [Finset.mem_coe, Out, mem_inter, mem_filter, mem_univ, true_and] at hz
        have hfx : f x.1 = b := (mem_filter.mp (mem_inter.mp x.2).2).2
        have hfφ : f (φ x) ≠ b := by
          have := hbip x.1 (φ x) (hφ_arc x)
          rw [hfx] at this
          exact this.symm
        have hfz : f z = b := by
          have := hbip (φ x) z hz.1
          cases hb : b <;> cases h1 : f (φ x) <;> cases h2 : f z <;> simp_all
        have hzFU : z ∈ FU := mem_inter.mpr ⟨hz.2, mem_filter.mpr ⟨mem_univ _, hfz⟩⟩
        exact ⟨⟨z, hzFU⟩, by simp [Out, P, hz.1], rfl⟩
      · intro _ _; rfl
    rw [hsum]
    exact hφ_mass x
  have hP_cyc : ∀ k, 2 ≤ k → k < m → ¬ Cycle P k := by
    intro k hk2 hkm ⟨g, _, hga⟩
    have hwalk : ∀ r : ℕ, r ≤ k →
        Walk A (2 * r) (g ⟨0, by omega⟩).1 (g ⟨r % k, Nat.mod_lt _ (by omega)⟩).1 := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨fun _ => (g ⟨0, by omega⟩).1, rfl, ?_, fun _ h => (Nat.not_lt_zero _ h).elim⟩
        simp [Nat.zero_mod]
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hstep2 : Walk A 2 (g ⟨r % k, Nat.mod_lt _ (by omega)⟩).1
            (g ⟨(r + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := by
          have ha := hga ⟨r % k, Nat.mod_lt _ (by omega)⟩
          have hmod : (r % k + 1) % k = (r + 1) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hstep_arc : A (φ (g ⟨r % k, Nat.mod_lt _ (by omega)⟩))
              (g ⟨(r + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := by
            convert ha using 2
            exact congrArg g (Fin.ext hmod.symm)
          exact walk_trans (walk_one (hφ_arc _)) (walk_one hstep_arc)
        have htr := walk_trans hprev hstep2
        have hmul : 2 * r + 2 = 2 * (r + 1) := by omega
        rwa [hmul] at htr
    have hclosed := hwalk k le_rfl
    have hmodk : k % k = 0 := Nat.mod_self k
    simp only [hmodk] at hclosed
    exact no_closed_walk hirr hcyc (2 * k) (by omega) (by omega) (g ⟨0, by omega⟩).1 hclosed
  have hres := general_order_bound P μW σ m hP_irr (fun x => hpos x.1) hσ hP_out hm hP_cyc
  have htot : ∑ x : W, μW x = ∑ v ∈ FU, μ v := by
    refine Finset.sum_nbij (fun x : W => x.1) (fun x _ => x.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hv⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
  rwa [htot] at hres

/-! ### Section 3: Conjunct 3 (Thin-Layer Rigidity) -/

private lemma thin_layers_odd {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (m : ℕ)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, 1 ≤ ∑ u ∈ Out A v, μ u)
    (hm : 4 ≤ m) (hcyc : ∀ k, 2 ≤ k → k < 2 * m → ¬ Cycle A k)
    (hprop : ProperSubgraphBound A m)
    (x : V) (i : ℕ) (hi2 : 2 ≤ i) (him : i ≤ m)
    (hθ : ∑ u ∈ Layer A (2 * i - 1) x, μ u < 1) :
    Tval m ≤ EvenCount A f μ (i - 1) x ∧
      (2 * m : ℝ) ≤ EvenCount A f μ (i - 1) x +
        OddCount A f μ (i - 1) x / (1 - ∑ u ∈ Layer A (2 * i - 1) x, μ u) := by
  let θ : ℝ := ∑ u ∈ Layer A (2 * i - 1) x, μ u
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  let F : Finset V := Ball A (2 * i - 2) x
  let U : Finset V := Finset.univ.filter (fun v => f v = f x)
  have hFU_eq : F ∩ U = (Ball A (2 * (i - 1)) x).filter (fun u => f u = f x) := by
    ext u
    have hsub : 2 * i - 2 = 2 * (i - 1) := by omega
    simp [F, U, hsub]
  have hFU'_eq : F.filter (fun u => f u ≠ f x) =
      (Ball A (2 * (i - 1) - 1) x).filter (fun u => f u ≠ f x) := by
    have hsub : 2 * i - 2 = 2 * (i - 1) := by omega
    simp only [F, hsub]
    exact ball_filter_odd_succ hbip (i - 1) x
  have hFx : x ∉ F := fun hx => (mem_ball_iff.mp hx).1 rfl
  have hFtop : F ≠ Finset.univ := fun h => hFx (h ▸ mem_univ x)
  have hOut_x_ne : (Out A x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hout x
    rw [hemp, Finset.sum_empty] at this
    linarith
  have hFU_ne : (F ∩ U).Nonempty := by
    rcases hOut_x_ne with ⟨y, hy⟩
    have hOut_y_ne : (Out A y).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have := hout y
      rw [hemp, Finset.sum_empty] at this
      linarith
    rcases hOut_y_ne with ⟨z, hz⟩
    have hyB1 : y ∈ Ball A 1 x := by rwa [ball_one_eq_out hirr x]
    have hzB2 : z ∈ Ball A 2 x := out_subset_ball_succ hirr hcyc (by omega) (Or.inl hyB1) hz
    have hzF : z ∈ F := ball_mono (by omega) x hzB2
    have hxy : A x y := (mem_filter.mp hy).2
    have hyz : A y z := (mem_filter.mp hz).2
    have hfz : f z = f x := by
      have h1 := hbip x y hxy
      have h2 := hbip y z hyz
      cases hfx : f x <;> cases hfy : f y <;> cases hfz' : f z <;> simp_all
    exact ⟨z, mem_inter.mpr ⟨hzF, mem_filter.mpr ⟨mem_univ _, hfz⟩⟩⟩
  have hFne : F.Nonempty := hFU_ne.mono Finset.inter_subset_left
  have hU'_out : ∀ y ∈ F, f y ≠ f x → Out A y ⊆ F := by
    intro y hy hfy
    have hy' : y ∈ Ball A (2 * (i - 1) - 1) x := by
      have : y ∈ F.filter (fun u => f u ≠ f x) := mem_filter.mpr ⟨hy, hfy⟩
      rw [hFU'_eq, mem_filter] at this
      exact this.1
    have hsub := out_subset_ball_succ hirr hcyc (k := 2 * (i - 1) - 1) (by omega) (Or.inl hy')
    have heq : 2 * (i - 1) - 1 + 1 = 2 * i - 2 := by omega
    rwa [heq] at hsub
  have hU_out : ∀ y ∈ F, f y = f x → 1 - θ ≤ ∑ z ∈ Out A y ∩ F, μ z := by
    intro y hy _
    have hsub : Out A y ⊆ Ball A (2 * i - 1) x := by
      have h1 := out_subset_ball_succ hirr hcyc (k := 2 * i - 2) (by omega) (Or.inl hy)
      have heq : 2 * i - 2 + 1 = 2 * i - 1 := by omega
      rwa [heq] at h1
    have hsplit : Out A y = (Out A y ∩ F) ∪ (Out A y ∩ Layer A (2 * i - 1) x) := by
      ext z
      simp only [mem_union, mem_inter, Layer, mem_sdiff]
      have h2 : 2 * i - 1 - 1 = 2 * i - 2 := by omega
      rw [h2]
      constructor
      · intro hz
        by_cases hzF : z ∈ F
        · exact Or.inl ⟨hz, hzF⟩
        · exact Or.inr ⟨hz, hsub hz, hzF⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj : Disjoint (Out A y ∩ F) (Out A y ∩ Layer A (2 * i - 1) x) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [mem_inter] at hz1 hz2
      rw [Layer, mem_sdiff] at hz2
      have h2 : 2 * i - 1 - 1 = 2 * i - 2 := by omega
      rw [h2] at hz2
      exact hz2.2.2 hz1.2
    have hle_θ : ∑ z ∈ Out A y ∩ Layer A (2 * i - 1) x, μ z ≤ θ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun v _ _ => le_of_lt (hpos v))
    have hsum : ∑ z ∈ Out A y, μ z =
        (∑ z ∈ Out A y ∩ F, μ z) + ∑ z ∈ Out A y ∩ Layer A (2 * i - 1) x, μ z := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    have hy1 := hout y
    linarith
  have hstep : ∀ y ∈ F ∩ U, ∃ w ∈ F, A y w ∧ (1 : ℝ) ≤ ∑ z ∈ Out A w ∩ F, μ z := by
    intro y hy
    have hyF : y ∈ F := (mem_inter.mp hy).1
    have hfy : f y = f x := (mem_filter.mp (mem_inter.mp hy).2).2
    have hmass := hU_out y hyF hfy
    have hne_out : (Out A y ∩ F).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hmass
      linarith
    rcases hne_out with ⟨w, hw⟩
    rw [mem_inter] at hw
    have hyw : A y w := (mem_filter.mp hw.1).2
    have hfw : f w ≠ f x := by
      have := hbip y w hyw
      rw [hfy] at this
      exact this.symm
    refine ⟨w, hw.2, hyw, ?_⟩
    have hsub := hU'_out w hw.2 hfw
    rw [Finset.inter_eq_left.mpr hsub]
    exact hout w
  have hproj := bipartite_projection A f μ F (f x) 1 m hirr hbip hpos zero_lt_one hm hcyc
    hFU_ne hstep
  rw [mul_one, hFU_eq] at hproj
  let ν : V → ℝ := fun v => if f v = f x then μ v else μ v / (1 - θ)
  have hν_pos : ∀ v ∈ F, 0 < ν v := by
    intro v _
    simp only [ν]
    split_ifs
    · exact hpos v
    · exact div_pos (hpos v) h1θ
  have hν_out : ∀ v ∈ F, 1 ≤ ∑ u ∈ Out A v ∩ F, ν u := by
    intro v hv
    by_cases hfv : f v = f x
    · have heq : ∑ u ∈ Out A v ∩ F, ν u = (∑ u ∈ Out A v ∩ F, μ u) / (1 - θ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hvu : A v u := (mem_filter.mp (mem_inter.mp hu).1).2
        have hfu : f u ≠ f x := by
          have := hbip v u hvu
          rw [hfv] at this
          exact this.symm
        simp [ν, hfu]
      rw [heq, le_div_iff₀ h1θ, one_mul]
      exact hU_out v hv hfv
    · have heq : ∑ u ∈ Out A v ∩ F, ν u = ∑ u ∈ Out A v ∩ F, μ u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hvu : A v u := (mem_filter.mp (mem_inter.mp hu).1).2
        have hfu : f u = f x := by
          have := hbip v u hvu
          cases h1 : f x <;> cases h2 : f v <;> cases h3 : f u <;> simp_all
        simp [ν, hfu]
      rw [heq, Finset.inter_eq_left.mpr (hU'_out v hv hfv)]
      exact hout v
  have hbound := hprop F hFne hFtop ν hν_pos hν_out
  have hν_sum : ∑ v ∈ F, ν v =
      EvenCount A f μ (i - 1) x + OddCount A f μ (i - 1) x / (1 - θ) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun v => f v = f x)]
    have h1 : ∑ v ∈ F.filter (fun v => f v = f x), ν v = EvenCount A f μ (i - 1) x := by
      have hf1 : F.filter (fun v => f v = f x) =
          (Ball A (2 * (i - 1)) x).filter (fun u => f u = f x) := by
        have hsub : 2 * i - 2 = 2 * (i - 1) := by omega
        simp [F, hsub]
      rw [hf1]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [ν, (mem_filter.mp hv).2]
    have h2 : ∑ v ∈ F.filter (fun v => ¬ f v = f x), ν v =
        OddCount A f μ (i - 1) x / (1 - θ) := by
      rw [hFU'_eq, OddCount, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [ν, (mem_filter.mp hv).2]
    rw [h1, h2]
  rw [hν_sum] at hbound
  exact ⟨hproj, hbound⟩

private lemma thin_layers_even {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (m : ℕ)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, 1 ≤ ∑ u ∈ Out A v, μ u)
    (hm : 4 ≤ m) (hcyc : ∀ k, 2 ≤ k → k < 2 * m → ¬ Cycle A k)
    (hprop : ProperSubgraphBound A m)
    (x : V) (i : ℕ) (hi2 : 2 ≤ i) (him : i ≤ m - 1)
    (hθ : ∑ u ∈ Layer A (2 * i) x, μ u < 1) :
    Tval m ≤ OddCount A f μ i x ∧
      (2 * m : ℝ) ≤ OddCount A f μ i x +
        EvenCount A f μ (i - 1) x / (1 - ∑ u ∈ Layer A (2 * i) x, μ u) := by
  let θ : ℝ := ∑ u ∈ Layer A (2 * i) x, μ u
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  let F : Finset V := Ball A (2 * i - 1) x
  let U' : Finset V := Finset.univ.filter (fun v => f v = !(f x))
  have hne_iff : ∀ u : V, f u = !(f x) ↔ f u ≠ f x := by
    intro u
    cases f u <;> cases f x <;> decide
  have hFU'_eq : F ∩ U' = (Ball A (2 * i - 1) x).filter (fun u => f u ≠ f x) := by
    ext u
    simp [F, U', hne_iff]
  have hFU_eq : F.filter (fun u => f u = f x) =
      (Ball A (2 * (i - 1)) x).filter (fun u => f u = f x) := by
    have hsub : 2 * i - 1 = 2 * (i - 1) + 1 := by omega
    simp only [F, hsub]
    exact ball_filter_even_succ hbip (i - 1) x
  have hFx : x ∉ F := fun hx => (mem_ball_iff.mp hx).1 rfl
  have hFtop : F ≠ Finset.univ := fun h => hFx (h ▸ mem_univ x)
  have hOut_x_ne : (Out A x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hout x
    rw [hemp, Finset.sum_empty] at this
    linarith
  have hFU'_ne : (F ∩ U').Nonempty := by
    rcases hOut_x_ne with ⟨y, hy⟩
    have hyB1 : y ∈ Ball A 1 x := by rwa [ball_one_eq_out hirr x]
    have hyF : y ∈ F := ball_mono (by omega) x hyB1
    have hfy : f y ≠ f x := (hbip x y (mem_filter.mp hy).2).symm
    exact ⟨y, mem_inter.mpr ⟨hyF, mem_filter.mpr ⟨mem_univ _, (hne_iff y).mpr hfy⟩⟩⟩
  have hFne : F.Nonempty := hFU'_ne.mono Finset.inter_subset_left
  have hU_out : ∀ y ∈ F, f y = f x → Out A y ⊆ F := by
    intro y hy hfy
    have hy' : y ∈ Ball A (2 * (i - 1)) x := by
      have : y ∈ F.filter (fun u => f u = f x) := mem_filter.mpr ⟨hy, hfy⟩
      rw [hFU_eq, mem_filter] at this
      exact this.1
    have hsub := out_subset_ball_succ hirr hcyc (k := 2 * (i - 1)) (by omega) (Or.inl hy')
    have heq : 2 * (i - 1) + 1 = 2 * i - 1 := by omega
    rwa [heq] at hsub
  have hU'_out : ∀ y ∈ F, f y ≠ f x → 1 - θ ≤ ∑ z ∈ Out A y ∩ F, μ z := by
    intro y hy _
    have hsub : Out A y ⊆ Ball A (2 * i) x := by
      have h1 := out_subset_ball_succ hirr hcyc (k := 2 * i - 1) (by omega) (Or.inl hy)
      have heq : 2 * i - 1 + 1 = 2 * i := by omega
      rwa [heq] at h1
    have hsplit : Out A y = (Out A y ∩ F) ∪ (Out A y ∩ Layer A (2 * i) x) := by
      ext z
      simp only [mem_union, mem_inter, Layer, mem_sdiff]
      constructor
      · intro hz
        by_cases hzF : z ∈ F
        · exact Or.inl ⟨hz, hzF⟩
        · exact Or.inr ⟨hz, hsub hz, hzF⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj : Disjoint (Out A y ∩ F) (Out A y ∩ Layer A (2 * i) x) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [mem_inter] at hz1 hz2
      rw [Layer, mem_sdiff] at hz2
      exact hz2.2.2 hz1.2
    have hle_θ : ∑ z ∈ Out A y ∩ Layer A (2 * i) x, μ z ≤ θ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun v _ _ => le_of_lt (hpos v))
    have hsum : ∑ z ∈ Out A y, μ z =
        (∑ z ∈ Out A y ∩ F, μ z) + ∑ z ∈ Out A y ∩ Layer A (2 * i) x, μ z := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    have hy1 := hout y
    linarith
  have hstep : ∀ y ∈ F ∩ U', ∃ w ∈ F, A y w ∧ (1 : ℝ) ≤ ∑ z ∈ Out A w ∩ F, μ z := by
    intro y hy
    have hyF : y ∈ F := (mem_inter.mp hy).1
    have hfy : f y ≠ f x := (hne_iff y).mp (mem_filter.mp (mem_inter.mp hy).2).2
    have hmass := hU'_out y hyF hfy
    have hne_out : (Out A y ∩ F).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hmass
      linarith
    rcases hne_out with ⟨w, hw⟩
    rw [mem_inter] at hw
    have hyw : A y w := (mem_filter.mp hw.1).2
    have hfw : f w = f x := by
      have := hbip y w hyw
      cases h1 : f x <;> cases h2 : f y <;> cases h3 : f w <;> simp_all
    refine ⟨w, hw.2, hyw, ?_⟩
    rw [Finset.inter_eq_left.mpr (hU_out w hw.2 hfw)]
    exact hout w
  have hproj := bipartite_projection A f μ F (!(f x)) 1 m hirr hbip hpos zero_lt_one hm hcyc
    hFU'_ne hstep
  rw [mul_one, hFU'_eq] at hproj
  let ν : V → ℝ := fun v => if f v = f x then μ v / (1 - θ) else μ v
  have hν_pos : ∀ v ∈ F, 0 < ν v := by
    intro v _
    simp only [ν]
    split_ifs
    · exact div_pos (hpos v) h1θ
    · exact hpos v
  have hν_out : ∀ v ∈ F, 1 ≤ ∑ u ∈ Out A v ∩ F, ν u := by
    intro v hv
    by_cases hfv : f v = f x
    · have heq : ∑ u ∈ Out A v ∩ F, ν u = ∑ u ∈ Out A v ∩ F, μ u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hvu : A v u := (mem_filter.mp (mem_inter.mp hu).1).2
        have hfu : f u ≠ f x := by
          have := hbip v u hvu
          rw [hfv] at this
          exact this.symm
        simp [ν, hfu]
      rw [heq, Finset.inter_eq_left.mpr (hU_out v hv hfv)]
      exact hout v
    · have heq : ∑ u ∈ Out A v ∩ F, ν u = (∑ u ∈ Out A v ∩ F, μ u) / (1 - θ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hvu : A v u := (mem_filter.mp (mem_inter.mp hu).1).2
        have hfu : f u = f x := by
          have := hbip v u hvu
          cases h1 : f x <;> cases h2 : f v <;> cases h3 : f u <;> simp_all
        simp [ν, hfu]
      rw [heq, le_div_iff₀ h1θ, one_mul]
      exact hU'_out v hv hfv
  have hbound := hprop F hFne hFtop ν hν_pos hν_out
  have hν_sum : ∑ v ∈ F, ν v =
      OddCount A f μ i x + EvenCount A f μ (i - 1) x / (1 - θ) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun v => f v = f x), add_comm]
    have h1 : ∑ v ∈ F.filter (fun v => f v = f x), ν v =
        EvenCount A f μ (i - 1) x / (1 - θ) := by
      rw [hFU_eq, EvenCount, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [ν, (mem_filter.mp hv).2]
    have h2 : ∑ v ∈ F.filter (fun v => ¬ f v = f x), ν v = OddCount A f μ i x := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [ν, (mem_filter.mp hv).2]
    rw [h1, h2]
  rw [hν_sum] at hbound
  exact ⟨hproj, hbound⟩

/-! ### Section 4: Small girths m = 1, 2, 3 -/

private lemma small_m1 {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ)
    (hbip : ∀ u v, A u v → f u ≠ f v) (hpos : ∀ v, 0 < μ v)
    (hout : ∀ v, 1 ≤ ∑ u ∈ Out A v, μ u) :
    (2 : ℝ) ≤ ∑ v : V, μ v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : (Out A v₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hout v₀
    rw [hemp, Finset.sum_empty] at this
    linarith
  rcases hne with ⟨v₁, hv₁⟩
  have hsub0 : Out A v₀ ⊆ Finset.univ.filter (fun u => f u ≠ f v₀) := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, (hbip v₀ u (mem_filter.mp hu).2).symm⟩
  have hsub1 : Out A v₁ ⊆ Finset.univ.filter (fun u => f u = f v₀) := by
    intro u hu
    have h1 := hbip v₀ v₁ (mem_filter.mp hv₁).2
    have h2 := hbip v₁ u (mem_filter.mp hu).2
    have heq : f u = f v₀ := by
      cases a : f v₀ <;> cases b : f v₁ <;> cases c : f u <;> simp_all
    exact mem_filter.mpr ⟨mem_univ _, heq⟩
  have h0 : 1 ≤ ∑ u ∈ Finset.univ.filter (fun u => f u ≠ f v₀), μ u :=
    le_trans (hout v₀) (Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun v _ _ => le_of_lt (hpos v)))
  have h1 : 1 ≤ ∑ u ∈ Finset.univ.filter (fun u => f u = f v₀), μ u :=
    le_trans (hout v₁) (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun v _ _ => le_of_lt (hpos v)))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => f u = f v₀)]
  linarith

private lemma small_m2 {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, 1 ≤ ∑ u ∈ Out A v, μ u)
    (hcyc : ∀ k, 2 ≤ k → k < 4 → ¬ Cycle A k) :
    (4 : ℝ) ≤ ∑ v : V, μ v := by
  let A₁ := Finset.univ.filter (fun v : V => f v = true)
  let A₂ := Finset.univ.filter (fun v : V => f v = false)
  let a := ∑ v ∈ A₁, μ v
  let b := ∑ v ∈ A₂, μ v
  have htot : ∑ v : V, μ v = a + b := by
    dsimp only [a, b]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => f v = true)]
    congr 1
  have hpc := pair_count hirr hcyc (fun v => le_of_lt (hpos v)) A₁ A₂ (i := 1) (j := 1) (by omega)
  have h1 : a ≤ ∑ x ∈ A₁, μ x * ∑ y ∈ Ball A 1 x ∩ A₂, μ y := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hsub : Out A x ⊆ A₂ := by
      intro y hy
      have hxy := hbip x y (mem_filter.mp hy).2
      have hfx : f x = true := (mem_filter.mp hx).2
      have hfy : f y = false := by cases h : f y <;> simp_all
      exact mem_filter.mpr ⟨mem_univ _, hfy⟩
    rw [ball_one_eq_out hirr x, Finset.inter_eq_left.mpr hsub]
    have := mul_le_mul_of_nonneg_left (hout x) (le_of_lt (hpos x))
    linarith
  have h2 : b ≤ ∑ y ∈ A₂, μ y * ∑ x ∈ Ball A 1 y ∩ A₁, μ x := by
    refine Finset.sum_le_sum fun y hy => ?_
    have hsub : Out A y ⊆ A₁ := by
      intro x hx
      have hyx := hbip y x (mem_filter.mp hx).2
      have hfy : f y = false := (mem_filter.mp hy).2
      have hfx : f x = true := by cases h : f x <;> simp_all
      exact mem_filter.mpr ⟨mem_univ _, hfx⟩
    rw [ball_one_eq_out hirr y, Finset.inter_eq_left.mpr hsub]
    have := mul_le_mul_of_nonneg_left (hout y) (le_of_lt (hpos y))
    linarith
  have hpos_tot : 0 < a + b := by
    rw [← htot]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (hpos v₀)
      (Finset.single_le_sum (fun v _ => le_of_lt (hpos v)) (mem_univ v₀))
  have hab : a + b ≤ a * b := by linarith
  rw [htot]
  nlinarith [sq_nonneg (a - b)]

private lemma small_m3_norm {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, ∑ u ∈ Out A v, μ u = 1)
    (hcyc : ∀ k, 2 ≤ k → k < 6 → ¬ Cycle A k) :
    (6 : ℝ) ≤ ∑ v : V, μ v := by
  have hpart : ∀ c : Bool,
      let U := Finset.univ.filter (fun v : V => f v = c)
      let U' := Finset.univ.filter (fun v : V => f v ≠ c)
      0 < ∑ v ∈ U, μ v ∧ 0 < ∑ v ∈ U', μ v ∧
      2 + (∑ v ∈ U, μ v) / (∑ v ∈ U', μ v) ≤ ∑ v ∈ U, μ v := by
    intro c
    let U := Finset.univ.filter (fun v : V => f v = c)
    let U' := Finset.univ.filter (fun v : V => f v ≠ c)
    let aU := ∑ v ∈ U, μ v
    let aU' := ∑ v ∈ U', μ v
    have hneU_pos : 0 < aU ∧ 0 < aU' := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hne0 : (Out A v₀).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have := hout v₀
        rw [hemp, Finset.sum_empty] at this
        linarith
      rcases hne0 with ⟨v₁, hv₁⟩
      have h01 : f v₀ ≠ f v₁ := hbip v₀ v₁ (mem_filter.mp hv₁).2
      by_cases hfc : f v₀ = c
      · have hv0U : v₀ ∈ U := mem_filter.mpr ⟨mem_univ _, hfc⟩
        have hv1U' : v₁ ∈ U' := mem_filter.mpr ⟨mem_univ _, by rw [← hfc]; exact h01.symm⟩
        exact ⟨lt_of_lt_of_le (hpos v₀)
            (Finset.single_le_sum (fun v _ => le_of_lt (hpos v)) hv0U),
          lt_of_lt_of_le (hpos v₁)
            (Finset.single_le_sum (fun v _ => le_of_lt (hpos v)) hv1U')⟩
      · have hv0U' : v₀ ∈ U' := mem_filter.mpr ⟨mem_univ _, hfc⟩
        have hv1U : v₁ ∈ U := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          cases h1 : f v₀ <;> cases h2 : f v₁ <;> cases h3 : c <;> simp_all
        exact ⟨lt_of_lt_of_le (hpos v₁)
            (Finset.single_le_sum (fun v _ => le_of_lt (hpos v)) hv1U),
          lt_of_lt_of_le (hpos v₀)
            (Finset.single_le_sum (fun v _ => le_of_lt (hpos v)) hv0U')⟩
    have haU : 0 < aU := hneU_pos.1
    have haU' : 0 < aU' := hneU_pos.2
    let ι : V → ℝ := fun y => ∑ x ∈ U, if A x y then μ x else 0
    have hι_nn : ∀ y, 0 ≤ ι y := fun y =>
      Finset.sum_nonneg fun x _ => by split_ifs <;> linarith [hpos x]
    have hstep_x : ∀ x ∈ U, 1 ≤ ∑ y ∈ Layer A 3 x, μ y * ι y := by
      intro x hx
      have hfx : f x = c := (mem_filter.mp hx).2
      let L₁ := Layer A 1 x
      let L₂ := Layer A 2 x
      let L₃ := Layer A 3 x
      have hL₁_eq : L₁ = Out A x := by
        simp only [L₁, Layer, Nat.sub_self, ball_zero, sdiff_empty]
        exact ball_one_eq_out hirr x
      have hL₁_mass : ∑ y ∈ L₁, μ y = 1 := by rw [hL₁_eq, hout x]
      have hL₁_out : ∀ y ∈ L₁, Out A y ⊆ L₂ := by
        intro y hy z hz
        have hyB1 : y ∈ Ball A 1 x := by rwa [ball_one_eq_out hirr x, ← hL₁_eq]
        have hzB2 : z ∈ Ball A 2 x := out_subset_ball_succ hirr hcyc (by omega) (Or.inl hyB1) hz
        simp only [L₂, Layer, mem_sdiff]
        refine ⟨hzB2, ?_⟩
        intro hzB1
        have hfy : f y ≠ f x := (hbip x y (mem_filter.mp (hL₁_eq ▸ hy)).2).symm
        have hfz1 : f z ≠ f x :=
          (hbip x z (mem_filter.mp ((ball_one_eq_out hirr x) ▸ hzB1)).2).symm
        have hfz2 : f z ≠ f y := (hbip y z (mem_filter.mp hz).2).symm
        cases a1 : f x <;> cases a2 : f y <;> cases a3 : f z <;> simp_all
      have hL₂_out : ∀ z ∈ L₂, Out A z ⊆ L₁ ∪ L₃ := by
        intro z hz w hw
        have hzB2 : z ∈ Ball A 2 x := (mem_sdiff.mp hz).1
        have hwB3 : w ∈ Ball A 3 x := out_subset_ball_succ hirr hcyc (by omega) (Or.inl hzB2) hw
        by_cases hwB2 : w ∈ Ball A 2 x
        · have hfz : f z = f x := layer_parity_even hbip (by omega) hz
          have hfw : f w ≠ f x := by
            have := hbip z w (mem_filter.mp hw).2
            rw [hfz] at this
            exact this.symm
          have hwB1 : w ∈ Ball A 1 x := by
            have := ball_filter_odd_succ hbip 1 x
            have hmem : w ∈ (Ball A 2 x).filter (fun u => f u ≠ f x) :=
              mem_filter.mpr ⟨hwB2, hfw⟩
            rw [this, mem_filter] at hmem
            exact hmem.1
          rw [ball_one_eq_out hirr x, ← hL₁_eq] at hwB1
          exact mem_union_left _ hwB1
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwB3, hwB2⟩)
      have hL₁L₃_disj : Disjoint L₁ L₃ := by
        rw [Finset.disjoint_left]
        intro w hw1 hw3
        rw [hL₁_eq, ← ball_one_eq_out hirr x] at hw1
        exact (mem_sdiff.mp hw3).2 (ball_mono (by omega) x hw1)
      have he12 : ∑ y ∈ L₁, μ y * ∑ z ∈ Out A y ∩ L₂, μ z = 1 := by
        trans ∑ y ∈ L₁, μ y
        · refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.inter_eq_left.mpr (hL₁_out y hy), hout y, mul_one]
        · exact hL₁_mass
      have he2_sum : (∑ z ∈ L₂, μ z * ∑ y ∈ Out A z ∩ L₁, μ y) +
          (∑ z ∈ L₂, μ z * ∑ y ∈ Out A z ∩ L₃, μ y) = ∑ z ∈ L₂, μ z := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [← mul_add, ← Finset.sum_union (hL₁L₃_disj.mono Finset.inter_subset_right
          Finset.inter_subset_right), ← Finset.inter_union_distrib_left,
          Finset.inter_eq_left.mpr (hL₂_out z hz), hout z, mul_one]
      have hpc12 : (∑ y ∈ L₁, μ y * ∑ z ∈ Out A y ∩ L₂, μ z) +
          (∑ z ∈ L₂, μ z * ∑ y ∈ Out A z ∩ L₁, μ y) ≤
          (∑ y ∈ L₁, μ y) * (∑ z ∈ L₂, μ z) := by
        have h := pair_count hirr hcyc (fun v => le_of_lt (hpos v)) L₁ L₂ (i := 1) (j := 1) (by omega)
        simpa only [ball_one_eq_out hirr] using h
      rw [hL₁_mass, one_mul, he12] at hpc12
      have he23_ge : 1 ≤ ∑ z ∈ L₂, μ z * ∑ y ∈ Out A z ∩ L₃, μ y := by linarith
      have he23_le : ∑ z ∈ L₂, μ z * ∑ y ∈ Out A z ∩ L₃, μ y ≤
          ∑ y ∈ L₃, μ y * ι y := by
        have hrew : ∑ z ∈ L₂, μ z * ∑ y ∈ Out A z ∩ L₃, μ y =
            ∑ y ∈ L₃, μ y * ∑ z ∈ L₂, if A z y then μ z else 0 := by
          trans ∑ z ∈ L₂, ∑ y ∈ L₃, if A z y then μ z * μ y else 0
          · refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y; simp [Out, and_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hrew]
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hpos y))
        have hL₂U : L₂ ⊆ U := by
          intro z hz
          exact mem_filter.mpr ⟨mem_univ _, (layer_parity_even hbip (by omega) hz).trans hfx⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg hL₂U (fun z _ _ => by
          split_ifs <;> linarith [hpos z])
      exact le_trans he23_ge he23_le
    have hint : aU ≤ ∑ y ∈ U', μ y * ι y * ∑ x ∈ U.filter (fun x => y ∈ Layer A 3 x), μ x := by
      have h1 : aU ≤ ∑ x ∈ U, μ x * ∑ y ∈ Layer A 3 x, μ y * ι y := by
        refine Finset.sum_le_sum fun x hx => ?_
        have := mul_le_mul_of_nonneg_left (hstep_x x hx) (le_of_lt (hpos x))
        linarith
      have h2 : ∑ x ∈ U, μ x * ∑ y ∈ Layer A 3 x, μ y * ι y =
          ∑ y ∈ U', μ y * ι y * ∑ x ∈ U.filter (fun x => y ∈ Layer A 3 x), μ x := by
        trans ∑ x ∈ U, ∑ y ∈ U', if y ∈ Layer A 3 x then μ x * (μ y * ι y) else 0
        · refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp only [mem_filter]
          constructor
          · intro hy
            refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hy⟩
            have hfx : f x = c := (mem_filter.mp hx).2
            rw [← hfx]
            exact layer_parity_odd hbip (by omega) hy
          · exact fun h => h.2
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          conv_rhs => rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rwa [h2] at h1
    have hy_cap : ∀ y ∈ U',
        ∑ x ∈ U.filter (fun x => y ∈ Layer A 3 x), μ x ≤ aU - 1 - ι y := by
      intro y hy
      have hfy : f y ≠ c := (mem_filter.mp hy).2
      let Iny := U.filter (fun x => A x y)
      let Outy := Out A y
      let S3 := U.filter (fun x => y ∈ Layer A 3 x)
      have hOuty_sub : Outy ⊆ U := by
        intro x hx
        have h1 := hbip y x (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        cases a1 : f y <;> cases a2 : f x <;> cases a3 : c <;> simp_all
      have hIn_Out : Disjoint Iny Outy := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hxy : A x y := (mem_filter.mp hx1).2
        have hyx : A y x := (mem_filter.mp hx2).2
        exact no_closed_walk hirr hcyc 2 (by omega) (by omega) x
          (walk_trans (walk_one hxy) (walk_one hyx))
      have hS3_In : Disjoint S3 Iny := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hyL3 : y ∈ Layer A 3 x := (mem_filter.mp hx1).2
        have hxy : A x y := (mem_filter.mp hx2).2
        have hyB1 : y ∈ Ball A 1 x := by
          rw [ball_one_eq_out hirr x]
          exact mem_filter.mpr ⟨mem_univ _, hxy⟩
        exact (mem_sdiff.mp hyL3).2 (ball_mono (by omega) x hyB1)
      have hS3_Out : Disjoint S3 Outy := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hyL3 : y ∈ Layer A 3 x := (mem_filter.mp hx1).2
        have hyx : A y x := (mem_filter.mp hx2).2
        have ⟨_, hwalk⟩ := mem_layer_walk hyL3
        exact no_closed_walk hirr hcyc 4 (by omega) (by omega) x
          (walk_trans hwalk (walk_one hyx))
      have hsub : S3 ∪ (Iny ∪ Outy) ⊆ U :=
        Finset.union_subset (Finset.filter_subset _ _)
          (Finset.union_subset (Finset.filter_subset _ _) hOuty_sub)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (hpos v))
      rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hS3_In, hS3_Out⟩),
        Finset.sum_union hIn_Out] at hle
      have hIn_mass : ∑ x ∈ Iny, μ x = ι y := by simp only [Iny, ι, Finset.sum_filter]
      have hOut_mass : ∑ x ∈ Outy, μ x = 1 := hout y
      linarith
    have hsum_ι : ∑ y ∈ U', μ y * ι y = aU := by
      trans ∑ x ∈ U, μ x * ∑ y ∈ Out A x, μ y
      · simp only [ι]
        trans ∑ y ∈ U', ∑ x ∈ U, if A x y then μ x * μ y else 0
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp only [Out, mem_filter, mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro hxy
            have hfx : f x = c := (mem_filter.mp hx).2
            exact ⟨mem_filter.mpr ⟨mem_univ _, by rw [← hfx]; exact (hbip x y hxy).symm⟩, hxy⟩
      · refine Finset.sum_congr rfl fun x _ => by rw [hout x, mul_one]
    have hcs := weighted_cauchy_schwarz U' μ ι (fun y _ => le_of_lt (hpos y))
    rw [hsum_ι] at hcs
    have hupper : ∑ y ∈ U', μ y * ι y * ∑ x ∈ U.filter (fun x => y ∈ Layer A 3 x), μ x ≤
        (aU - 1) * aU - ∑ y ∈ U', μ y * ι y ^ 2 := by
      have hle1 : ∑ y ∈ U', μ y * ι y * ∑ x ∈ U.filter (fun x => y ∈ Layer A 3 x), μ x ≤
          ∑ y ∈ U', μ y * ι y * (aU - 1 - ι y) := by
        refine Finset.sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_left (hy_cap y hy)
          (mul_nonneg (le_of_lt (hpos y)) (hι_nn y))
      have hrew : ∑ y ∈ U', μ y * ι y * (aU - 1 - ι y) =
          (aU - 1) * (∑ y ∈ U', μ y * ι y) - ∑ y ∈ U', μ y * ι y ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hrew, hsum_ι] at hle1
      exact hle1
    have hquad : aU ^ 2 / aU' ≤ ∑ y ∈ U', μ y * ι y ^ 2 := by
      rw [div_le_iff₀ haU']
      linarith
    have hfinal : 2 + aU / aU' ≤ aU := by
      have h1 : aU ≤ (aU - 1) * aU - aU ^ 2 / aU' := by linarith
      have h2 : aU * (2 + aU / aU') ≤ aU * aU := by
        have : aU ^ 2 / aU' = aU * (aU / aU') := by ring
        linarith
      exact le_of_mul_le_mul_left h2 haU
    exact ⟨haU, haU', hfinal⟩
  have ht := hpart true
  have hf := hpart false
  let a := ∑ v ∈ Finset.univ.filter (fun v : V => f v = true), μ v
  let b := ∑ v ∈ Finset.univ.filter (fun v : V => f v = false), μ v
  have hneq_true : Finset.univ.filter (fun v : V => f v ≠ true) =
      Finset.univ.filter (fun v : V => f v = false) := by
    ext v; cases f v <;> simp
  have hneq_false : Finset.univ.filter (fun v : V => f v ≠ false) =
      Finset.univ.filter (fun v : V => f v = true) := by
    ext v; cases f v <;> simp
  have ha : 0 < a := ht.1
  have hb : 0 < b := hf.1
  have hta : 2 + a / b ≤ a := by simpa [a, b, hneq_true] using ht.2.2
  have hfb : 2 + b / a ≤ b := by simpa [a, b, hneq_false] using hf.2.2
  have htot : ∑ v : V, μ v = a + b := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => f v = true), hneq_true]
  have hab : 2 ≤ a / b + b / a := by
    have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    have h2 : (a / b + b / a) * (a * b) = a ^ 2 + b ^ 2 := by field_simp
    have h3 : 2 * (a * b) ≤ (a / b + b / a) * (a * b) := by linarith
    exact le_of_mul_le_mul_right h3 (mul_pos ha hb)
  rw [htot]
  linarith

private lemma small_m3 {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, 1 ≤ ∑ u ∈ Out A v, μ u)
    (hcyc : ∀ k, 2 ≤ k → k < 6 → ¬ Cycle A k) :
    (6 : ℝ) ≤ ∑ v : V, μ v := by
  obtain ⟨F, ν, hFne, hνpos, hνout, hνle⟩ :=
    Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound.1 V A μ hirr hpos hout
  let W := { v : V // v ∈ F }
  have : Nonempty W := let ⟨x, hx⟩ := hFne; ⟨⟨x, hx⟩⟩
  let AW : W → W → Prop := fun u v => A u.1 v.1
  let fW : W → Bool := fun u => f u.1
  let νW : W → ℝ := fun u => ν u.1
  have hAW_out : ∀ u : W, ∑ v ∈ Out AW u, νW v = 1 := by
    intro u
    have heq : ∑ v ∈ Out AW u, νW v = ∑ v ∈ Out A u.1 ∩ F, ν v := by
      refine Finset.sum_nbij (fun v : W => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      · intro v hv
        simp only [Out, AW, mem_filter, mem_univ, true_and, mem_inter] at hv ⊢
        exact ⟨hv, v.2⟩
      · intro v hv
        simp only [Finset.mem_coe, Out, mem_inter, mem_filter, mem_univ, true_and] at hv
        exact ⟨⟨v, hv.2⟩, by simp [Out, AW, hv.1], rfl⟩
    rw [heq]
    exact hνout u.1 u.2
  have hAW_cyc : ∀ k, 2 ≤ k → k < 6 → ¬ Cycle AW k := by
    intro k hk2 hk6 ⟨g, hginj, hga⟩
    exact hcyc k hk2 hk6 ⟨fun i => (g i).1, fun i j h => hginj (Subtype.ext h), hga⟩
  have hres := small_m3_norm AW fW νW (fun u => hirr u.1) (fun u v h => hbip u.1 v.1 h)
    (fun u => hνpos u.1 u.2) hAW_out hAW_cyc
  have htot : ∑ u : W, νW u = ∑ v ∈ F, ν v :=
    Finset.sum_nbij (fun u : W => u.1) (fun u _ => u.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hv⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
  linarith

/-! ### Section 5: Girth Ten (m = 5), modularized into Claims 1–4 + core -/

private lemma g10_cl1_in {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (b₁ : Bool)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, ∑ u ∈ Out A v, μ u = 1)
    (hcyc : ∀ k, 2 ≤ k → k < 10 → ¬ Cycle A k)
    (hprop : ProperSubgraphBound A 5)
    (hb_lt_5 : ∑ v ∈ Finset.univ.filter (fun v => f v ≠ b₁), μ v < 5)
    (y : V) (hy : y ∈ Finset.univ.filter (fun v => f v ≠ b₁)) :
    (∑ x ∈ Finset.univ.filter (fun v => f v = b₁), if A x y then μ x else 0) ≤
      (∑ v ∈ Finset.univ.filter (fun v => f v = b₁), μ v) - 3414 / 1000 := by
  let A₁ := Finset.univ.filter (fun v : V => f v = b₁)
  let A₂ := Finset.univ.filter (fun v : V => f v ≠ b₁)
  let a := ∑ v ∈ A₁, μ v
  let b := ∑ v ∈ A₂, μ v
  let M : ℝ := 3414 / 1000
  have hT5 : Tval 5 = M := rfl
  have hout_ge : ∀ v, 1 ≤ ∑ u ∈ Out A v, μ u := fun v => le_of_eq (hout v).symm
  by_contra hgt
  push Not at hgt
  have hfy : f y ≠ b₁ := (mem_filter.mp hy).2
  have hC4_lt : OddCount A f μ 4 y < M := by
    have hsub1 : (Ball A 7 y).filter (fun u => f u ≠ f y) ⊆ A₁.filter (fun u => ¬ A u y) := by
      intro u hu
      rw [mem_filter] at hu ⊢
      have hfu : f u = b₁ := by
        cases c1 : f y <;> cases c2 : f u <;> cases c3 : b₁ <;> simp_all
      refine ⟨mem_filter.mpr ⟨mem_univ _, hfu⟩, ?_⟩
      intro huy
      rcases (mem_ball_iff.mp hu.1).2 with ⟨j, hj1, hj7, hwj⟩
      exact no_closed_walk hirr hcyc (j + 1) (by omega) (by omega) y
        (walk_trans hwj (walk_one huy))
    have hle1 : OddCount A f μ 4 y ≤ ∑ u ∈ A₁.filter (fun u => ¬ A u y), μ u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun v _ _ => le_of_lt (hpos v))
    have hsplit : (∑ u ∈ A₁.filter (fun u => A u y), μ u) +
        (∑ u ∈ A₁.filter (fun u => ¬ A u y), μ u) = a :=
      Finset.sum_filter_add_sum_filter_not A₁ (fun u => A u y) μ
    have hι_eq : ∑ u ∈ A₁.filter (fun u => A u y), μ u =
        ∑ x ∈ A₁, if A x y then μ x else 0 := by
      simp [Finset.sum_filter]
    have hgt' : a - M < ∑ x ∈ A₁, if A x y then μ x else 0 := hgt
    linarith
  have hnot_thin_even : ∀ j, 2 ≤ j → j ≤ 4 → 1 ≤ ∑ u ∈ Layer A (2 * j) y, μ u := by
    intro j hj2 hj4
    by_contra hltj
    push Not at hltj
    have hth := (thin_layers_even A f μ 5 hirr hbip hpos hout_ge (by omega) hcyc hprop
      y j hj2 (by omega) hltj).1
    rw [hT5] at hth
    have hmono := oddCount_mono (A := A) (f := f) hpos hj4 y
    linarith
  have hY4_lt : EvenCount A f μ 4 y < b := by
    have hsub : (Ball A 8 y).filter (fun u => f u = f y) ⊆ A₂.erase y := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_erase]
      refine ⟨(mem_ball_iff.mp hu.1).1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [hu.2]; exact hfy
    have hle : EvenCount A f μ 4 y ≤ ∑ u ∈ A₂.erase y, μ u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (hpos v))
    have herase : ∑ u ∈ A₂.erase y, μ u + μ y = b := Finset.sum_erase_add A₂ μ hy
    linarith [hpos y]
  have hY4_step := evenCount_step hbip μ (i := 4) (by omega) y
  have hY3_step := evenCount_step hbip μ (i := 3) (by omega) y
  have hY2_step := evenCount_step hbip μ (i := 2) (by omega) y
  have hL8 := hnot_thin_even 4 (by omega) (by omega)
  have hL6 := hnot_thin_even 3 (by omega) (by omega)
  have hL4 := hnot_thin_even 2 (by omega) (by omega)
  have hY3_lt : EvenCount A f μ 3 y < 4 := by linarith
  have hY2_lt : EvenCount A f μ 2 y < 3 := by linarith
  have hY1_lt : EvenCount A f μ 1 y < 2 := by linarith
  have hL3_ge : 1 ≤ ∑ u ∈ Layer A 3 y, μ u := by
    by_contra hlt3
    push Not at hlt3
    have hth := (thin_layers_odd A f μ 5 hirr hbip hpos hout_ge (by omega) hcyc hprop
      y 2 (by omega) (by omega) hlt3).1
    rw [hT5] at hth
    norm_num [M] at hth hY1_lt
    linarith
  have hL5_ge : 1 ≤ ∑ u ∈ Layer A 5 y, μ u := by
    by_contra hlt5
    push Not at hlt5
    have hth := (thin_layers_odd A f μ 5 hirr hbip hpos hout_ge (by omega) hcyc hprop
      y 3 (by omega) (by omega) hlt5).1
    rw [hT5] at hth
    norm_num [M] at hth hY2_lt
    linarith
  have hC1 : OddCount A f μ 1 y = 1 := by rw [oddCount_one hirr hbip, hout y]
  have hC2_step := oddCount_step hbip μ (i := 2) (by omega) y
  have hC3_step := oddCount_step hbip μ (i := 3) (by omega) y
  have hC4_step := oddCount_step hbip μ (i := 4) (by omega) y
  have hC3_ge : 3 ≤ OddCount A f μ 3 y := by linarith
  let θ : ℝ := ∑ u ∈ Layer A 7 y, μ u
  have hθ_eq : θ = OddCount A f μ 4 y - OddCount A f μ 3 y := by simp only [θ]; linarith
  have hθ_lt : θ < M - 3 := by linarith
  have hθ_lt1 : θ < 1 := by norm_num [M] at hθ_lt ⊢; linarith
  have hth4 := (thin_layers_odd A f μ 5 hirr hbip hpos hout_ge (by omega) hcyc hprop
    y 4 (by omega) (by omega) hθ_lt1).2
  have h1θ : 0 < 1 - θ := by linarith
  have hmul : (10 - EvenCount A f μ 3 y) * (1 - θ) ≤ OddCount A f μ 3 y := by
    have : 10 - EvenCount A f μ 3 y ≤ OddCount A f μ 3 y / (1 - θ) := by
      norm_num at hth4; linarith
    rwa [le_div_iff₀ h1θ] at this
  have hmul2 : 6 * (1 - θ) < OddCount A f μ 3 y := by nlinarith
  have hmul3 : OddCount A f μ 3 y < M - θ := by linarith
  norm_num [M] at hθ_lt hmul2 hmul3
  linarith

private lemma g10_cl2_square {V : Type} [Fintype V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (b₁ : Bool)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, ∑ u ∈ Out A v, μ u = 1)
    (hcyc : ∀ k, 2 ≤ k → k < 10 → ¬ Cycle A k) :
    let A₁ := Finset.univ.filter (fun v : V => f v = b₁)
    let A₂ := Finset.univ.filter (fun v : V => f v ≠ b₁)
    let p : V → ℝ := fun x => ∑ y ∈ A₂, if A y x then μ y else 0
    ∑ x ∈ A₁, μ x * (p x ^ 2 + 2 * p x * OddCount A f μ 2 x) ≤ (∑ v ∈ A₂, μ v) ^ 2 := by
  dsimp only
  let A₁ := Finset.univ.filter (fun v : V => f v = b₁)
  let A₂ := Finset.univ.filter (fun v : V => f v ≠ b₁)
  let b : ℝ := ∑ v ∈ A₂, μ v
  let p : V → ℝ := fun x => ∑ y ∈ A₂, if A y x then μ y else 0
  have hp_nn : ∀ x, 0 ≤ p x := fun x =>
    Finset.sum_nonneg fun y _ => by split_ifs <;> linarith [hpos y]
  have hsum_p : ∑ x ∈ A₁, μ x * p x = b := by
    trans ∑ y ∈ A₂, μ y * ∑ x ∈ Out A y, μ x
    · simp only [p]
      trans ∑ x ∈ A₁, ∑ y ∈ A₂, if A y x then μ x * μ y else 0
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun x _ => mul_comm _ _
        ext x
        simp only [Out, mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hyx
          have hfy : f y ≠ b₁ := (mem_filter.mp hy).2
          have hfx : f x = b₁ := by
            have := hbip y x hyx
            cases c1 : f y <;> cases c2 : f x <;> cases c3 : b₁ <;> simp_all
          exact ⟨mem_filter.mpr ⟨mem_univ _, hfx⟩, hyx⟩
    · refine Finset.sum_congr rfl fun y _ => by rw [hout y, mul_one]
  -- Auxiliary bipartite relation H
  let H : V → V → Prop := fun u v =>
    (f u = b₁ ∧ v ∈ Ball A 3 u ∧ f v ≠ b₁) ∨ (f u ≠ b₁ ∧ A u v)
  have hH_no_2 : ∀ x w, f x = b₁ → f w ≠ b₁ → H x w → ¬ H w x := by
    intro x w hfx hfw hxw hwx
    have hxw' : w ∈ Ball A 3 x := by
      rcases hxw with ⟨_, hwB, _⟩ | ⟨hne, _⟩
      · exact hwB
      · exact (hne hfx).elim
    have hwx' : A w x := by
      rcases hwx with ⟨heq, _⟩ | ⟨_, hwa⟩
      · exact (hfw heq).elim
      · exact hwa
    rcases (mem_ball_iff.mp hxw').2 with ⟨l, hl1, hl3, hwl⟩
    exact no_closed_walk hirr hcyc (l + 1) (by omega) (by omega) x (walk_trans hwl (walk_one hwx'))
  have hH_no_4 : ∀ y x' w x, f y ≠ b₁ → A y x' → w ∈ Ball A 3 x' → f w ≠ b₁ →
      A w x → ¬ (y ∈ Ball A 3 x) := by
    intro y x' w x _ hyx' hwB _ hwx hyB
    rcases (mem_ball_iff.mp hwB).2 with ⟨l2, hl21, hl23, hw2⟩
    rcases (mem_ball_iff.mp hyB).2 with ⟨l4, hl41, hl43, hw4⟩
    have hw := walk_trans (walk_trans (walk_trans (walk_one hyx') hw2) (walk_one hwx)) hw4
    exact no_closed_walk hirr hcyc (((1 + l2) + 1) + l4) (by omega) (by omega) y hw
  let Reach : V → V → Prop := fun y x =>
    x ∉ Out A y ∧ ∃ x' ∈ Out A y, ∃ w ∈ A₂, w ∈ Ball A 3 x' ∧ A w x
  have hstep_y : ∀ y ∈ A₂,
      ∑ x ∈ Out A y, μ x * OddCount A f μ 2 x ≤
        ∑ x ∈ A₁.filter (Reach y), μ x * p x := by
    intro y hy
    have hfy : f y ≠ b₁ := (mem_filter.mp hy).2
    let Sy := Out A y
    let Ty := A₂.filter (fun w => ∃ x ∈ Sy, w ∈ Ball A 3 x)
    let Ry := A₁.filter (Reach y)
    have hSy_sub : Sy ⊆ A₁ := by
      intro x hx
      have hyx := hbip y x (mem_filter.mp hx).2
      have hfx : f x = b₁ := by
        cases c1 : f y <;> cases c2 : f x <;> cases c3 : b₁ <;> simp_all
      exact mem_filter.mpr ⟨mem_univ _, hfx⟩
    have hSy_mass : ∑ x ∈ Sy, μ x = 1 := hout y
    have heST : ∑ x ∈ Sy, μ x * ∑ w ∈ Ty.filter (fun w => w ∈ Ball A 3 x), μ w =
        ∑ x ∈ Sy, μ x * OddCount A f μ 2 x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      have hfx : f x = b₁ := (mem_filter.mp (hSy_sub hx)).2
      ext w
      simp only [Ty, A₂, mem_filter, mem_univ, true_and, hfx]
      constructor
      · rintro ⟨⟨hfw, _⟩, hwB⟩
        exact ⟨hwB, hfw⟩
      · rintro ⟨hwB, hfw⟩
        exact ⟨⟨hfw, ⟨x, hx, hwB⟩⟩, hwB⟩
    have heTS_plus : (∑ x ∈ Sy, μ x * ∑ w ∈ Ty.filter (fun w => w ∈ Ball A 3 x), μ w) +
        (∑ w ∈ Ty, μ w * ∑ x ∈ Sy.filter (fun x => A w x), μ x) ≤
        (∑ x ∈ Sy, μ x) * (∑ w ∈ Ty, μ w) := by
      have h1 : ∑ x ∈ Sy, μ x * ∑ w ∈ Ty.filter (fun w => w ∈ Ball A 3 x), μ w =
          ∑ x ∈ Sy, ∑ w ∈ Ty, if w ∈ Ball A 3 x then μ x * μ w else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      have h2 : ∑ w ∈ Ty, μ w * ∑ x ∈ Sy.filter (fun x => A w x), μ x =
          ∑ x ∈ Sy, ∑ w ∈ Ty, if A w x then μ x * μ w else 0 := by
        trans ∑ w ∈ Ty, ∑ x ∈ Sy, if A w x then μ x * μ w else 0
        · refine Finset.sum_congr rfl fun w _ => ?_
          conv_lhs => rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]
      rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hm0 : 0 ≤ μ x * μ w := mul_nonneg (le_of_lt (hpos x)) (le_of_lt (hpos w))
      have hfx : f x = b₁ := (mem_filter.mp (hSy_sub hx)).2
      have hfw : f w ≠ b₁ := (mem_filter.mp (mem_filter.mp hw).1).2
      by_cases h1w : w ∈ Ball A 3 x
      · have h2w : ¬ A w x := fun hwa =>
          hH_no_2 x w hfx hfw (Or.inl ⟨hfx, h1w, hfw⟩) (Or.inr ⟨hfw, hwa⟩)
        simp [h1w, h2w]
      · by_cases h2w : A w x
        · simp [h1w, h2w]
        · simp [h1w, h2w, hm0]
    rw [hSy_mass, one_mul, heST] at heTS_plus
    have heT_tot : (∑ w ∈ Ty, μ w * ∑ x ∈ Sy.filter (fun x => A w x), μ x) +
        (∑ w ∈ Ty, μ w * ∑ x ∈ Ry.filter (fun x => A w x), μ x) = ∑ w ∈ Ty, μ w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwA2 : w ∈ A₂ := (mem_filter.mp hw).1
      have hfw : f w ≠ b₁ := (mem_filter.mp hwA2).2
      rcases (mem_filter.mp hw).2 with ⟨x', hx', hxw⟩
      rw [← mul_add]
      have hdisj : Disjoint (Sy.filter (fun x => A w x)) (Ry.filter (fun x => A w x)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (mem_filter.mp (mem_filter.mp hx2).1).2.1 (mem_filter.mp hx1).1
      rw [← Finset.sum_union hdisj]
      have hunion : Sy.filter (fun x => A w x) ∪ Ry.filter (fun x => A w x) = Out A w := by
        ext x
        simp only [mem_union, mem_filter, Out, mem_univ, true_and]
        constructor
        · rintro (⟨_, hwx⟩ | ⟨_, hwx⟩) <;> exact hwx
        · intro hwx
          by_cases hxS : x ∈ Sy
          · exact Or.inl ⟨hxS, hwx⟩
          · refine Or.inr ⟨mem_filter.mpr ⟨?_, hxS, x', hx', w, hwA2, hxw, hwx⟩, hwx⟩
            have hfx : f x = b₁ := by
              have := hbip w x hwx
              cases c1 : f w <;> cases c2 : f x <;> cases c3 : b₁ <;> simp_all
            exact mem_filter.mpr ⟨mem_univ _, hfx⟩
      rw [hunion, hout w, mul_one]
    have heTR_ge : ∑ x ∈ Sy, μ x * OddCount A f μ 2 x ≤
        ∑ w ∈ Ty, μ w * ∑ x ∈ Ry.filter (fun x => A w x), μ x := by linarith
    have heTR_le : ∑ w ∈ Ty, μ w * ∑ x ∈ Ry.filter (fun x => A w x), μ x ≤
        ∑ x ∈ Ry, μ x * p x := by
      have hrew_tr : ∑ w ∈ Ty, μ w * ∑ x ∈ Ry.filter (fun x => A w x), μ x =
          ∑ x ∈ Ry, μ x * ∑ w ∈ Ty, if A w x then μ w else 0 := by
        trans ∑ w ∈ Ty, ∑ x ∈ Ry, if A w x then μ x * μ w else 0
        · refine Finset.sum_congr rfl fun w _ => ?_
          conv_lhs => rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      rw [hrew_tr]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hpos x))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => by split_ifs <;> linarith [hpos w])
    exact le_trans heTR_ge heTR_le
  have hint1 : ∑ x ∈ A₁, μ x * p x * OddCount A f μ 2 x ≤
      ∑ x ∈ A₁, μ x * p x * ∑ y ∈ A₂.filter (fun y => Reach y x), μ y := by
    have hLHS : ∑ y ∈ A₂, μ y * ∑ x ∈ Out A y, μ x * OddCount A f μ 2 x =
        ∑ x ∈ A₁, μ x * p x * OddCount A f μ 2 x := by
      trans ∑ y ∈ A₂, ∑ x ∈ A₁, if A y x then μ y * (μ x * OddCount A f μ 2 x) else 0
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Out, mem_filter, mem_univ, true_and]
        constructor
        · intro hyx
          have hfy : f y ≠ b₁ := (mem_filter.mp hy).2
          have hfx : f x = b₁ := by
            have := hbip y x hyx
            cases c1 : f y <;> cases c2 : f x <;> cases c3 : b₁ <;> simp_all
          exact ⟨mem_filter.mpr ⟨mem_univ _, hfx⟩, hyx⟩
        · exact fun h => h.2
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [p, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hRHS : ∑ y ∈ A₂, μ y * ∑ x ∈ A₁.filter (Reach y), μ x * p x =
        ∑ x ∈ A₁, μ x * p x * ∑ y ∈ A₂.filter (fun y => Reach y x), μ y := by
      trans ∑ y ∈ A₂, ∑ x ∈ A₁, if Reach y x then μ y * (μ x * p x) else 0
      · refine Finset.sum_congr rfl fun y _ => ?_
        conv_lhs => rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [← hLHS, ← hRHS]
    exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hstep_y y hy)
      (le_of_lt (hpos y))
  have hcap_x : ∀ x ∈ A₁,
      ∑ y ∈ A₂.filter (fun y => Reach y x), μ y ≤ b - p x - OddCount A f μ 2 x := by
    intro x hx
    have hfx : f x = b₁ := (mem_filter.mp hx).2
    let Rx := A₂.filter (fun y => Reach y x)
    let Inx := A₂.filter (fun y => A y x)
    let OutHx := (Ball A 3 x).filter (fun y => f y ≠ f x)
    have hOutHx_sub : OutHx ⊆ A₂ := by
      intro y hy
      have hfy := (mem_filter.mp hy).2
      rw [hfx] at hfy
      exact mem_filter.mpr ⟨mem_univ _, hfy⟩
    have hIn_Out : Disjoint Inx OutHx := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyx : A y x := (mem_filter.mp hy1).2
      have hfy : f y ≠ b₁ := (mem_filter.mp (mem_filter.mp hy1).1).2
      exact hH_no_2 x y hfx hfy (Or.inl ⟨hfx, (mem_filter.mp hy2).1, hfy⟩) (Or.inr ⟨hfy, hyx⟩)
    have hR_In : Disjoint Rx Inx := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (mem_filter.mp hy1).2.1 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy2).2⟩)
    have hR_Out : Disjoint Rx OutHx := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hfy : f y ≠ b₁ := (mem_filter.mp (mem_filter.mp hy1).1).2
      rcases (mem_filter.mp hy1).2.2 with ⟨x', hx', w, hwA2, hwB, hwx⟩
      exact hH_no_4 y x' w x hfy (mem_filter.mp hx').2 hwB (mem_filter.mp hwA2).2 hwx
        (mem_filter.mp hy2).1
    have hsub : Rx ∪ (Inx ∪ OutHx) ⊆ A₂ :=
      Finset.union_subset (Finset.filter_subset _ _)
        (Finset.union_subset (Finset.filter_subset _ _) hOutHx_sub)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (hpos v))
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hR_In, hR_Out⟩),
      Finset.sum_union hIn_Out] at hle
    have hIn_m : ∑ y ∈ Inx, μ y = p x := by simp [Inx, p, Finset.sum_filter]
    have hOut_m : ∑ y ∈ OutHx, μ y = OddCount A f μ 2 x := rfl
    linarith
  have hint2 : ∑ x ∈ A₁, μ x * p x * OddCount A f μ 2 x ≤
      ∑ x ∈ A₁, μ x * p x * (b - p x - OddCount A f μ 2 x) :=
    le_trans hint1 (Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (hcap_x x hx) (mul_nonneg (le_of_lt (hpos x)) (hp_nn x)))
  have hrew : ∑ x ∈ A₁, μ x * (p x ^ 2 + 2 * p x * OddCount A f μ 2 x) =
      b * (∑ x ∈ A₁, μ x * p x) -
        ((∑ x ∈ A₁, μ x * p x * (b - p x - OddCount A f μ 2 x)) -
          ∑ x ∈ A₁, μ x * p x * OddCount A f μ 2 x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hrew, hsum_p]
  linarith

private lemma g10_cl3_a_lower {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (b₁ : Bool)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, ∑ u ∈ Out A v, μ u = 1)
    (hcyc : ∀ k, 2 ≤ k → k < 10 → ¬ Cycle A k)
    (hprop : ProperSubgraphBound A 5)
    (hA1_ne : (Finset.univ.filter (fun v : V => f v = b₁)).Nonempty)
    (hab_ge : ∑ v ∈ Finset.univ.filter (fun v => f v ≠ b₁), μ v ≤
      ∑ v ∈ Finset.univ.filter (fun v => f v = b₁), μ v)
    (hsum_lt : ∑ v ∈ Finset.univ.filter (fun v => f v = b₁), μ v +
      ∑ v ∈ Finset.univ.filter (fun v => f v ≠ b₁), μ v < 10)
    (hb_ge_M : (3414 / 1000 : ℝ) ≤ ∑ v ∈ Finset.univ.filter (fun v => f v ≠ b₁), μ v) :
    516 / 100 < ∑ v ∈ Finset.univ.filter (fun v => f v = b₁), μ v := by
  let A₁ := Finset.univ.filter (fun v : V => f v = b₁)
  let A₂ := Finset.univ.filter (fun v : V => f v ≠ b₁)
  let a : ℝ := ∑ v ∈ A₁, μ v
  let b : ℝ := ∑ v ∈ A₂, μ v
  let M : ℝ := 3414 / 1000
  let p : V → ℝ := fun x => ∑ y ∈ A₂, if A y x then μ y else 0
  let ι : V → ℝ := fun y => ∑ x ∈ A₁, if A x y then μ x else 0
  have hT5 : Tval 5 = M := rfl
  have hout_ge : ∀ v, 1 ≤ ∑ u ∈ Out A v, μ u := fun v => le_of_eq (hout v).symm
  have ha_ge_M : M ≤ a := le_trans hb_ge_M hab_ge
  have hb_lt_5 : b < 5 := by linarith
  have ha_pos : 0 < a := by norm_num [M] at ha_ge_M; linarith
  have hb_pos : 0 < b := by norm_num [M] at hb_ge_M; linarith
  have hp_nn : ∀ x, 0 ≤ p x := fun x =>
    Finset.sum_nonneg fun y _ => by split_ifs <;> linarith [hpos y]
  have hsum_p : ∑ x ∈ A₁, μ x * p x = b := by
    trans ∑ y ∈ A₂, μ y * ∑ x ∈ Out A y, μ x
    · simp only [p]
      trans ∑ x ∈ A₁, ∑ y ∈ A₂, if A y x then μ x * μ y else 0
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun x _ => mul_comm _ _
        ext x
        simp only [Out, mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hyx
          have hfy : f y ≠ b₁ := (mem_filter.mp hy).2
          have hfx : f x = b₁ := by
            have := hbip y x hyx
            cases c1 : f y <;> cases c2 : f x <;> cases c3 : b₁ <;> simp_all
          exact ⟨mem_filter.mpr ⟨mem_univ _, hfx⟩, hyx⟩
    · refine Finset.sum_congr rfl fun y _ => by rw [hout y, mul_one]
  have hcl2 := g10_cl2_square A f μ b₁ hirr hbip hpos hout hcyc
  have hcs := weighted_cauchy_schwarz A₁ μ p (fun x _ => le_of_lt (hpos x))
  rw [hsum_p] at hcs
  have hp2_ge : b ^ 2 / a ≤ ∑ x ∈ A₁, μ x * p x ^ 2 := by
    rw [div_le_iff₀ ha_pos]; linarith
  have hsplit2 : ∑ x ∈ A₁, μ x * (p x ^ 2 + 2 * p x * OddCount A f μ 2 x) =
      (∑ x ∈ A₁, μ x * p x ^ 2) + 2 * ∑ x ∈ A₁, μ x * p x * OddCount A f μ 2 x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h2pC : 2 * ∑ x ∈ A₁, μ x * p x * OddCount A f μ 2 x ≤ b ^ 2 * (1 - 1 / a) := by
    have : b ^ 2 * (1 - 1 / a) = b ^ 2 - b ^ 2 / a := by ring
    linarith
  obtain ⟨x₀, hx₀, hx₀_min⟩ := Finset.exists_min_image A₁ (fun x => OddCount A f μ 2 x) hA1_ne
  have hmin_sum : b * OddCount A f μ 2 x₀ ≤ ∑ x ∈ A₁, μ x * p x * OddCount A f μ 2 x := by
    rw [← hsum_p, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (hx₀_min x hx) (mul_nonneg (le_of_lt (hpos x)) (hp_nn x))
  have hC2_le : OddCount A f μ 2 x₀ ≤ b * (1 - 1 / a) / 2 := by
    have h1 : 2 * b * OddCount A f μ 2 x₀ ≤ b ^ 2 * (1 - 1 / a) := by linarith
    have h2 : (2 * b) * OddCount A f μ 2 x₀ ≤ (2 * b) * (b * (1 - 1 / a) / 2) := by linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hC2_lt2 : OddCount A f μ 2 x₀ < 2 := by
    by_cases ha5 : a < 5
    · have h1 : b * (1 - 1 / a) ≤ a * (1 - 1 / a) := by
        have : 0 ≤ 1 - 1 / a := by
          rw [sub_nonneg, div_le_one ha_pos]; norm_num [M] at ha_ge_M; linarith
        exact mul_le_mul_of_nonneg_right hab_ge this
      have h2 : a * (1 - 1 / a) = a - 1 := by field_simp
      linarith
    · have h1 : 0 < 1 - 1 / a := by
        rw [sub_pos, div_lt_one ha_pos]; norm_num [M] at ha_ge_M; linarith
      have h2 : b * (1 - 1 / a) < (10 - a) * (1 - 1 / a) :=
        mul_lt_mul_of_pos_right (by linarith) h1
      have h3 : (10 - a) * (1 - 1 / a) ≤ 4 := by
        have hid : 4 - (10 - a) * (1 - 1 / a) = (a - 5) * (a - 2) / a := by field_simp; ring
        have hnn : 0 ≤ (a - 5) * (a - 2) / a := div_nonneg (by nlinarith) (le_of_lt ha_pos)
        linarith
      linarith
  have hC1_0 : OddCount A f μ 1 x₀ = 1 := by rw [oddCount_one hirr hbip, hout x₀]
  have hC2_step0 := oddCount_step hbip μ (i := 2) (by omega) x₀
  have hL3_lt1 : ∑ u ∈ Layer A 3 x₀, μ u < 1 := by linarith
  have hE1_M : M ≤ EvenCount A f μ 1 x₀ := by
    have := (thin_layers_odd A f μ 5 hirr hbip hpos hout_ge (by omega) hcyc hprop
      x₀ 2 (by omega) (by omega) hL3_lt1).1
    rwa [hT5] at this
  have hE1_eq : EvenCount A f μ 1 x₀ = ∑ z ∈ Layer A 2 x₀, μ z := by
    have h := evenCount_step hbip μ (i := 1) le_rfl x₀
    rw [evenCount_zero, zero_add] at h
    exact h
  have hL2_ub : ∑ z ∈ Layer A 2 x₀, μ z ≤ (a - M) * OddCount A f μ 2 x₀ := by
    let C2S := (Ball A 3 x₀).filter (fun u => f u ≠ f x₀)
    have hL2_sub : Layer A 2 x₀ ⊆ A₁ := by
      intro z hz
      have hfx0 : f x₀ = b₁ := (mem_filter.mp hx₀).2
      exact mem_filter.mpr ⟨mem_univ _, (layer_parity_even hbip (by omega) hz).trans hfx0⟩
    have hL2_out : ∀ z ∈ Layer A 2 x₀, Out A z ⊆ C2S := by
      intro z hz w hw
      have hzB2 : z ∈ Ball A 2 x₀ := (mem_sdiff.mp hz).1
      have hwB3 : w ∈ Ball A 3 x₀ := out_subset_ball_succ hirr hcyc (by omega) (Or.inl hzB2) hw
      have hfz : f z = f x₀ := layer_parity_even hbip (by omega) hz
      have hfw : f w ≠ f x₀ := by
        have := hbip z w (mem_filter.mp hw).2
        rw [hfz] at this
        exact this.symm
      exact mem_filter.mpr ⟨hwB3, hfw⟩
    have h1 : ∑ z ∈ Layer A 2 x₀, μ z =
        ∑ z ∈ Layer A 2 x₀, μ z * ∑ w ∈ Out A z ∩ C2S, μ w := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.inter_eq_left.mpr (hL2_out z hz), hout z, mul_one]
    have h2 : ∑ z ∈ Layer A 2 x₀, μ z * ∑ w ∈ Out A z ∩ C2S, μ w ≤
        ∑ w ∈ C2S, μ w * ι w := by
      have hrew2 : ∑ z ∈ Layer A 2 x₀, μ z * ∑ w ∈ Out A z ∩ C2S, μ w =
          ∑ w ∈ C2S, μ w * ∑ z ∈ Layer A 2 x₀, if A z w then μ z else 0 := by
        trans ∑ z ∈ Layer A 2 x₀, ∑ w ∈ C2S, if A z w then μ z * μ w else 0
        · refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext w; simp [Out, and_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [hrew2]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hpos w))
      exact Finset.sum_le_sum_of_subset_of_nonneg hL2_sub
        (fun z _ _ => by split_ifs <;> linarith [hpos z])
    have h3 : ∑ w ∈ C2S, μ w * ι w ≤ ∑ w ∈ C2S, μ w * (a - M) := by
      refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hpos w))
      have hfx0 : f x₀ = b₁ := (mem_filter.mp hx₀).2
      have hfw : f w ≠ b₁ := by rw [← hfx0]; exact (mem_filter.mp hw).2
      exact g10_cl1_in A f μ b₁ hirr hbip hpos hout hcyc hprop hb_lt_5 w
        (mem_filter.mpr ⟨mem_univ _, hfw⟩)
    have h3' : ∑ w ∈ C2S, μ w * (a - M) = (a - M) * OddCount A f μ 2 x₀ := by
      rw [← Finset.sum_mul, mul_comm]; rfl
    linarith
  have hM_le : M ≤ (a - M) * (b * (1 - 1 / a) / 2) := by
    have haM : 0 ≤ a - M := by linarith
    have hmul := mul_le_mul_of_nonneg_left hC2_le haM
    have hE1_eq' : EvenCount A f μ 1 x₀ = ∑ z ∈ Layer A 2 x₀, μ z := by
      simpa only [Nat.mul_one] using hE1_eq
    exact le_trans hE1_M (by rw [hE1_eq']; exact le_trans hL2_ub hmul)
  have h1a_pos : 0 < 1 - 1 / a := by
    rw [sub_pos, div_lt_one ha_pos]; norm_num [M] at ha_ge_M; linarith
  have haM_pos : 0 < a - M := by
    by_contra hle
    push Not at hle
    have : a = M := le_antisymm (by linarith) ha_ge_M
    rw [this, sub_self, zero_mul] at hM_le
    norm_num [M] at hM_le
  have hM_lt_psi : M < (a - M) * ((10 - a) * (1 - 1 / a) / 2) := by
    have hltb : b * (1 - 1 / a) / 2 < (10 - a) * (1 - 1 / a) / 2 := by
      have := mul_lt_mul_of_pos_right (show b < 10 - a by linarith) h1a_pos
      linarith
    exact lt_of_le_of_lt hM_le (mul_lt_mul_of_pos_left hltb haM_pos)
  by_contra hale
  push Not at hale
  have hclear : 2 * M * a < (a - M) * (10 - a) * (a - 1) := by
    have hmul := mul_lt_mul_of_pos_right hM_lt_psi (show 0 < 2 * a by linarith)
    have hrhs : (a - M) * ((10 - a) * (1 - 1 / a) / 2) * (2 * a) =
        (a - M) * (10 - a) * (a - 1) := by field_simp
    have hlhs : M * (2 * a) = 2 * M * a := by ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hprod_le : (a - M) * (10 - a) ≤ (516 / 100 - M) * (10 - 516 / 100) := by
    have hid : (516 / 100 - M) * (10 - 516 / 100) - (a - M) * (10 - a) =
        (516 / 100 - a) * (10 + M - 516 / 100 - a) := by ring
    norm_num [M] at hid ha_ge_M hale ⊢
    nlinarith
  have ha1_le : (a - 1) / a ≤ (516 / 100 - 1) / (516 / 100) := by
    rw [div_le_div_iff₀ ha_pos (by norm_num)]
    linarith
  have hfinal_lt : (a - M) * (10 - a) * ((a - 1) / a) ≤
      (516 / 100 - M) * (10 - 516 / 100) * ((516 / 100 - 1) / (516 / 100)) := by
    refine mul_le_mul hprod_le ha1_le ?_ ?_
    · exact div_nonneg (by norm_num [M] at ha_ge_M; linarith) (le_of_lt ha_pos)
    · norm_num [M]
  have hdiv_lt : 2 * M < (a - M) * (10 - a) * ((a - 1) / a) := by
    have h1 : 2 * M < ((a - M) * (10 - a) * (a - 1)) / a := by
      rwa [lt_div_iff₀ ha_pos]
    have h2 : ((a - M) * (10 - a) * (a - 1)) / a = (a - M) * (10 - a) * ((a - 1) / a) := by ring
    linarith
  norm_num [M] at hfinal_lt hdiv_lt
  linarith

private lemma g10_cl4_point {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ) (b₁ : Bool)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, ∑ u ∈ Out A v, μ u = 1)
    (hcyc : ∀ k, 2 ≤ k → k < 10 → ¬ Cycle A k)
    (hprop : ProperSubgraphBound A 5)
    (ha_lo : 516 / 100 < ∑ v ∈ Finset.univ.filter (fun v => f v = b₁), μ v)
    (ha_hi : ∑ v ∈ Finset.univ.filter (fun v => f v = b₁), μ v < 10 - 3414 / 1000)
    (x : V) (hx : x ∈ Finset.univ.filter (fun v => f v = b₁)) :
    let A₁ := Finset.univ.filter (fun v : V => f v = b₁)
    let A₂ := Finset.univ.filter (fun v : V => f v ≠ b₁)
    let a : ℝ := ∑ v ∈ A₁, μ v
    let M : ℝ := 3414 / 1000
    let κ : ℝ := (10 - a) / a
    let δ : ℝ := 1 / (11 - a)
    let η : ℝ := 2 * κ * δ + δ ^ 2
    let p : V → ℝ := fun u => ∑ y ∈ A₂, if A y u then μ y else 0
    2 * (κ + 2) * p x - κ ^ 2 - η * (EvenCount A f μ 2 x - 2) / (M - 1) ≤
      p x ^ 2 + 2 * p x * OddCount A f μ 2 x := by
  let A₁ := Finset.univ.filter (fun v : V => f v = b₁)
  let A₂ := Finset.univ.filter (fun v : V => f v ≠ b₁)
  let a : ℝ := ∑ v ∈ A₁, μ v
  let M : ℝ := 3414 / 1000
  let κ : ℝ := (10 - a) / a
  let δ : ℝ := 1 / (11 - a)
  let η : ℝ := 2 * κ * δ + δ ^ 2
  let p : V → ℝ := fun u => ∑ y ∈ A₂, if A y u then μ y else 0
  have hT5 : Tval 5 = M := rfl
  have hout_ge : ∀ v, 1 ≤ ∑ u ∈ Out A v, μ u := fun v => le_of_eq (hout v).symm
  have ha_pos : 0 < a := by linarith
  have h11a_pos : 0 < 11 - a := by norm_num [M] at ha_hi; linarith
  have hM1_pos : 0 < M - 1 := by norm_num [M]
  have hκ_lo : 51 / 100 < κ := by
    rw [lt_div_iff₀ ha_pos]; norm_num [M] at ha_hi; linarith
  have hκ_hi : κ < 1 := by rw [div_lt_one ha_pos]; linarith
  have hδ_pos : 0 < δ := one_div_pos.mpr h11a_pos
  have hδ_hi : δ < 227 / 1000 := by
    rw [div_lt_iff₀ h11a_pos]; norm_num [M] at ha_hi; linarith
  have hη_pos : 0 < η := by positivity
  have hpx_nn : 0 ≤ p x := Finset.sum_nonneg fun y _ => by split_ifs <;> linarith [hpos y]
  have hE1_ge : 1 ≤ EvenCount A f μ 1 x := by
    have hstep := evenCount_step hbip μ (i := 1) le_rfl x
    rw [evenCount_zero, zero_add] at hstep
    rw [hstep]
    have hne : (Out A x).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have := hout x
      rw [hemp, Finset.sum_empty] at this
      linarith
    rcases hne with ⟨y, hy⟩
    have hsub : Out A y ⊆ Layer A 2 x := by
      intro z hz
      have hyB1 : y ∈ Ball A 1 x := by rwa [ball_one_eq_out hirr x]
      have hzB2 : z ∈ Ball A 2 x := out_subset_ball_succ hirr hcyc (by omega) (Or.inl hyB1) hz
      rw [Layer, mem_sdiff]
      refine ⟨hzB2, ?_⟩
      intro hzB1
      have h1 := hbip x y (mem_filter.mp hy).2
      have h2 := hbip y z (mem_filter.mp hz).2
      have h3 := hbip x z (mem_filter.mp ((ball_one_eq_out hirr x) ▸ hzB1)).2
      cases a1 : f x <;> cases a2 : f y <;> cases a3 : f z <;> simp_all
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (hpos v))
    rwa [hout y] at this
  by_cases hY2 : EvenCount A f μ 2 x < 2
  · have hE2_step := evenCount_step hbip μ (i := 2) (by omega) x
    have hL4_lt1 : ∑ u ∈ Layer A 4 x, μ u < 1 := by linarith
    have hC2_geM : M ≤ OddCount A f μ 2 x := by
      have := (thin_layers_even A f μ 5 hirr hbip hpos hout_ge (by omega) hcyc hprop
        x 2 (by omega) (by omega) hL4_lt1).1
      rwa [hT5] at this
    have hY2_ge1 : 1 ≤ EvenCount A f μ 2 x :=
      le_trans hE1_ge (evenCount_mono hpos (by omega) x)
    have hη_bound : η / (M - 1) < κ ^ 2 := by
      rw [div_lt_iff₀ hM1_pos]
      have h1 : η < 454 / 1000 * κ + 516 / 10000 := by simp only [η]; nlinarith
      norm_num [M] at hκ_lo hκ_hi h1 ⊢
      nlinarith [sq_nonneg (κ - 51 / 100)]
    have hterm : -η * (EvenCount A f μ 2 x - 2) / (M - 1) ≤ η / (M - 1) := by
      have : -η * (EvenCount A f μ 2 x - 2) ≤ η := by nlinarith
      exact div_le_div_of_nonneg_right this (le_of_lt hM1_pos)
    have hMκ : κ + 2 ≤ M := by norm_num [M]; linarith
    have h1 : 2 * (κ + 2) * p x ≤ 2 * p x * OddCount A f μ 2 x := by nlinarith
    have h2 : 0 ≤ p x ^ 2 := sq_nonneg (p x)
    have h3 : -η * (EvenCount A f μ 2 x - 2) / (M - 1) =
        -(η * (EvenCount A f μ 2 x - 2) / (M - 1)) := by ring
    linarith
  · push Not at hY2
    by_cases hC2 : 2 ≤ OddCount A f μ 2 x
    · have hterm_nn : 0 ≤ η * (EvenCount A f μ 2 x - 2) / (M - 1) :=
        div_nonneg (mul_nonneg (le_of_lt hη_pos) (by linarith)) (le_of_lt hM1_pos)
      nlinarith [sq_nonneg (p x - κ)]
    · push Not at hC2
      have hC1 : OddCount A f μ 1 x = 1 := by rw [oddCount_one hirr hbip, hout x]
      have hC2_step := oddCount_step hbip μ (i := 2) (by omega) x
      have hL3_lt1 : ∑ u ∈ Layer A 3 x, μ u < 1 := by linarith
      have hth := thin_layers_odd A f μ 5 hirr hbip hpos hout_ge (by omega) hcyc hprop
        x 2 (by omega) (by omega) hL3_lt1
      rw [hT5] at hth
      have hL4_ge1 : 1 ≤ ∑ u ∈ Layer A 4 x, μ u := by
        by_contra hlt4
        push Not at hlt4
        have hth2 := (thin_layers_even A f μ 5 hirr hbip hpos hout_ge (by omega) hcyc hprop
          x 2 (by omega) (by omega) hlt4).1
        rw [hT5] at hth2
        norm_num [M] at hth2
        linarith
      have hE2_step := evenCount_step hbip μ (i := 2) (by omega) x
      have hY2_ge : M + 1 ≤ EvenCount A f μ 2 x := by linarith [hth.1]
      have hY2_lt_a : EvenCount A f μ 2 x < a := by
        have hfx : f x = b₁ := (mem_filter.mp hx).2
        have hsub : (Ball A 4 x).filter (fun u => f u = f x) ⊆ A₁.erase x := by
          intro u hu
          rw [mem_filter] at hu
          rw [mem_erase]
          refine ⟨(mem_ball_iff.mp hu.1).1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          rw [hu.2, hfx]
        have hle : EvenCount A f μ 2 x ≤ ∑ u ∈ A₁.erase x, μ u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (hpos v))
        have herase : ∑ u ∈ A₁.erase x, μ u + μ x = a := Finset.sum_erase_add A₁ μ hx
        linarith [hpos x]
      have hY1_lt : EvenCount A f μ 1 x < a - 1 := by linarith
      have h2C_pos : 0 < 2 - OddCount A f μ 2 x := by linarith
      have h1θ_eq : 1 - ∑ u ∈ Layer A 3 x, μ u = 2 - OddCount A f μ 2 x := by linarith
      have hth2 := hth.2
      simp only [Nat.reduceSub, Nat.cast_ofNat] at hth2
      rw [h1θ_eq, hC1] at hth2
      have hinv_ge : 11 - a < 1 / (2 - OddCount A f μ 2 x) := by
        norm_num at hth2
        rw [one_div]
        linarith
      have hC2_gt : 2 - δ < OddCount A f μ 2 x := by
        have h1 : (11 - a) * (2 - OddCount A f μ 2 x) < 1 := by
          rwa [lt_div_iff₀ h2C_pos] at hinv_ge
        have h2 : 2 - OddCount A f μ 2 x < δ := by
          rw [lt_div_iff₀ h11a_pos]; linarith
        linarith
      have hterm_ge : η ≤ η * (EvenCount A f μ 2 x - 2) / (M - 1) := by
        rw [le_div_iff₀ hM1_pos]
        have : M - 1 ≤ EvenCount A f μ 2 x - 2 := by linarith
        nlinarith
      have hquad : 2 * (κ + 2) * p x - κ ^ 2 - η ≤ p x ^ 2 + 2 * (2 - δ) * p x := by
        simp only [η]; nlinarith [sq_nonneg (p x - κ - δ)]
      nlinarith

private lemma g10_final_contradiction (a b : ℝ)
    (hsum_lt : a + b < 10) (hb_ge_M : 3414 / 1000 ≤ b)
    (ha_lo : 516 / 100 < a) (ha_hi : a < 10 - 3414 / 1000)
    (hint4 : let M : ℝ := 3414 / 1000
      let κ : ℝ := (10 - a) / a
      let δ : ℝ := 1 / (11 - a)
      let η : ℝ := 2 * κ * δ + δ ^ 2
      2 * (κ + 2) * b - κ ^ 2 * a - η / (M - 1) * (a ^ 2 / 2 - 2 * a) ≤ b ^ 2) : False := by
  dsimp only at hint4
  let M : ℝ := 3414 / 1000
  let κ : ℝ := (10 - a) / a
  let δ : ℝ := 1 / (11 - a)
  let η : ℝ := 2 * κ * δ + δ ^ 2
  have ha_pos : 0 < a := by linarith
  have h10a_pos : 0 < 10 - a := by norm_num [M] at ha_hi; linarith
  have h11a_pos : 0 < 11 - a := by norm_num [M] at ha_hi; linarith
  have hκ_pos : 0 < κ := div_pos h10a_pos ha_pos
  have hκ_hi : κ < 1 := by rw [div_lt_one ha_pos]; linarith
  have hδ_pos : 0 < δ := one_div_pos.mpr h11a_pos
  have hb_mono : b ^ 2 - 2 * (κ + 2) * b < (10 - a) ^ 2 - 2 * (κ + 2) * (10 - a) := by
    have hid : ((10 - a) ^ 2 - 2 * (κ + 2) * (10 - a)) - (b ^ 2 - 2 * (κ + 2) * b) =
        (10 - a - b) * (10 - a + b - 2 * (κ + 2)) := by ring
    have h1 : 0 < 10 - a - b := by linarith
    have h2 : 0 < 10 - a + b - 2 * (κ + 2) := by norm_num [M] at hb_ge_M ha_hi; linarith
    nlinarith
  let ξ : ℝ := 4 - (10 - a) * (1 - 1 / a)
  let ω : ℝ := (2 * δ + δ ^ 2 / κ) / (2 * (M - 1))
  have hmain_ineq : ξ < ω * (a - 4) := by
    have h1 : -κ ^ 2 * a - η / (M - 1) * (a ^ 2 / 2 - 2 * a) <
        (10 - a) ^ 2 - 2 * (κ + 2) * (10 - a) := by linarith
    have hκa : κ * a = 10 - a := div_mul_cancel₀ _ (ne_of_gt ha_pos)
    have hid1 : (10 - a) ^ 2 - 2 * (κ + 2) * (10 - a) + κ ^ 2 * a = -(10 - a) * ξ := by
      simp only [ξ]
      have : (10 - a) * (1 - 1 / a) = (10 - a) - κ := by simp only [κ]; field_simp
      rw [this]
      nlinarith [hκa]
    have hid2 : η / (M - 1) * (a ^ 2 / 2 - 2 * a) = (10 - a) * (ω * (a - 4)) := by
      simp only [ω, η, κ]
      field_simp
      ring
    have h2 : (10 - a) * ξ < (10 - a) * (ω * (a - 4)) := by linarith
    exact lt_of_mul_lt_mul_left h2 (le_of_lt h10a_pos)
  have hξ_step : ∀ t₀ : ℝ, 516 / 100 ≤ t₀ → t₀ ≤ a →
      (4 - (10 - t₀) * (1 - 1 / t₀)) + 6 / 10 * (a - t₀) ≤ ξ := by
    intro t₀ ht0 hta
    have ht0_pos : 0 < t₀ := by linarith
    have hid : ξ - (4 - (10 - t₀) * (1 - 1 / t₀)) = (a - t₀) * (1 - 10 / (a * t₀)) := by
      simp only [ξ]; field_simp; ring
    have h10 : 10 / (a * t₀) ≤ 4 / 10 := by
      rw [div_le_iff₀ (mul_pos ha_pos ht0_pos)]
      nlinarith
    nlinarith
  by_cases ha53 : a ≤ 53 / 10
  · have hδ53 : δ ≤ 1 / (11 - 53 / 10) := by
      simp only [δ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hκ53 : (10 - 53 / 10) / (53 / 10) ≤ κ := by
      simp only [κ]
      rw [div_le_div_iff₀ (by norm_num) ha_pos]
      linarith
    have hω_le : ω ≤ 81 / 1000 := by
      have h1 : δ ^ 2 / κ ≤ (1 / (57 / 10)) ^ 2 / ((47 / 10) / (53 / 10)) := by
        have hsq : δ ^ 2 ≤ (1 / (57 / 10)) ^ 2 := by
          have h57 : (11 : ℝ) - 53 / 10 = 57 / 10 := by norm_num
          rw [h57] at hδ53
          nlinarith
        exact div_le_div₀ (by positivity) hsq (by norm_num) (by linarith)
      simp only [ω]
      rw [div_le_iff₀ (by norm_num [M])]
      norm_num [M] at hδ53 h1 ⊢
      linarith
    have hξ_ge := hξ_step (516 / 100) le_rfl (le_of_lt ha_lo)
    norm_num at hξ_ge
    nlinarith
  · push Not at ha53
    have ha_hi' : a < 10 - M := ha_hi
    have hδM : δ ≤ 1 / (1 + M) := by
      simp only [δ]; exact one_div_le_one_div_of_le (by norm_num [M]) (by linarith)
    have hκM : M / (10 - M) ≤ κ := by
      simp only [κ]
      rw [div_le_div_iff₀ (by norm_num [M]) ha_pos]
      nlinarith
    have hω_le : ω ≤ 116 / 1000 := by
      have h1 : δ ^ 2 / κ ≤ (1 / (1 + M)) ^ 2 / (M / (10 - M)) := by
        have hsq : δ ^ 2 ≤ (1 / (1 + M)) ^ 2 := by nlinarith
        exact div_le_div₀ (by positivity) hsq (by norm_num [M]) hκM
      simp only [ω]
      rw [div_le_iff₀ (by norm_num [M])]
      norm_num [M] at hδM h1 ⊢
      linarith
    have hξ_ge := hξ_step (53 / 10) (by norm_num) (le_of_lt ha53)
    norm_num at hξ_ge
    nlinarith

private lemma girth_ten_core {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ)
    (hirr : ∀ i, ¬ A i i) (hbip : ∀ u v, A u v → f u ≠ f v)
    (hpos : ∀ v, 0 < μ v) (hout : ∀ v, ∑ u ∈ Out A v, μ u = 1)
    (hcyc : ∀ k, 2 ≤ k → k < 10 → ¬ Cycle A k)
    (hprop : ProperSubgraphBound A 5) :
    (10 : ℝ) ≤ ∑ v : V, μ v := by
  by_contra hlt
  push Not at hlt
  let mT := ∑ v ∈ Finset.univ.filter (fun v : V => f v = true), μ v
  let mF := ∑ v ∈ Finset.univ.filter (fun v : V => f v = false), μ v
  let b₁ : Bool := if mF ≤ mT then true else false
  let A₁ : Finset V := Finset.univ.filter (fun v => f v = b₁)
  let A₂ : Finset V := Finset.univ.filter (fun v => f v ≠ b₁)
  let a : ℝ := ∑ v ∈ A₁, μ v
  let b : ℝ := ∑ v ∈ A₂, μ v
  have hab_ge : b ≤ a := by
    by_cases h : mF ≤ mT
    · have hA1 : A₁ = Finset.univ.filter (fun v : V => f v = true) := by simp [A₁, b₁, h]
      have hA2 : A₂ = Finset.univ.filter (fun v : V => f v = false) := by
        ext v; cases hv : f v <;> simp [A₂, b₁, h, hv]
      simp only [a, b, hA1, hA2]; exact h
    · have hA1 : A₁ = Finset.univ.filter (fun v : V => f v = false) := by simp [A₁, b₁, h]
      have hA2 : A₂ = Finset.univ.filter (fun v : V => f v = true) := by
        ext v; cases hv : f v <;> simp [A₂, b₁, h, hv]
      simp only [a, b, hA1, hA2]; linarith
  have htot : a + b = ∑ v : V, μ v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => f v = b₁)]
  have hsum_lt : a + b < 10 := by linarith
  let M : ℝ := 3414 / 1000
  have hT5 : Tval 5 = M := rfl
  have hparts_ne : A₁.Nonempty ∧ A₂.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hne : (Out A v₀).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have := hout v₀
      rw [hemp, Finset.sum_empty] at this
      linarith
    rcases hne with ⟨v₁, hv₁⟩
    have h01 := hbip v₀ v₁ (mem_filter.mp hv₁).2
    by_cases h0 : f v₀ = b₁
    · exact ⟨⟨v₀, mem_filter.mpr ⟨mem_univ _, h0⟩⟩,
        ⟨v₁, mem_filter.mpr ⟨mem_univ _, by rw [← h0]; exact h01.symm⟩⟩⟩
    · have h1 : f v₁ = b₁ := by
        cases c1 : f v₀ <;> cases c2 : f v₁ <;> cases c3 : b₁ <;> simp_all
      exact ⟨⟨v₁, mem_filter.mpr ⟨mem_univ _, h1⟩⟩,
        ⟨v₀, mem_filter.mpr ⟨mem_univ _, h0⟩⟩⟩
  have hb_ge_M : M ≤ b := by
    have hA2_eq : Finset.univ ∩ Finset.univ.filter (fun v => f v = !b₁) = A₂ := by
      ext v; cases hv : f v <;> cases hb1 : b₁ <;> simp [A₂, hv, hb1]
    have hne2 : (Finset.univ ∩ Finset.univ.filter (fun v => f v = !b₁)).Nonempty := by
      rw [hA2_eq]; exact hparts_ne.2
    have hstep : ∀ x ∈ Finset.univ ∩ Finset.univ.filter (fun v => f v = !b₁),
        ∃ y ∈ Finset.univ, A x y ∧ (1 : ℝ) ≤ ∑ z ∈ Out A y ∩ Finset.univ, μ z := by
      intro x _
      have hne : (Out A x).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have := hout x
        rw [hemp, Finset.sum_empty] at this
        linarith
      rcases hne with ⟨y, hy⟩
      exact ⟨y, mem_univ _, (mem_filter.mp hy).2, by rw [Finset.inter_univ, hout y]⟩
    have hproj := bipartite_projection A f μ Finset.univ (!b₁) 1 5 hirr hbip hpos
      zero_lt_one (by omega) hcyc hne2 hstep
    rw [hT5, mul_one, hA2_eq] at hproj
    exact hproj
  have ha_lt : a < 10 - M := by linarith
  have hcl3 : 516 / 100 < a :=
    g10_cl3_a_lower A f μ b₁ hirr hbip hpos hout hcyc hprop hparts_ne.1 hab_ge hsum_lt hb_ge_M
  have hcl2 := g10_cl2_square A f μ b₁ hirr hbip hpos hout hcyc
  let p : V → ℝ := fun x => ∑ y ∈ A₂, if A y x then μ y else 0
  have hsum_p : ∑ x ∈ A₁, μ x * p x = b := by
    trans ∑ y ∈ A₂, μ y * ∑ x ∈ Out A y, μ x
    · simp only [p]
      trans ∑ x ∈ A₁, ∑ y ∈ A₂, if A y x then μ x * μ y else 0
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun x _ => mul_comm _ _
        ext x
        simp only [Out, mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hyx
          have hfy : f y ≠ b₁ := (mem_filter.mp hy).2
          have hfx : f x = b₁ := by
            have := hbip y x hyx
            cases c1 : f y <;> cases c2 : f x <;> cases c3 : b₁ <;> simp_all
          exact ⟨mem_filter.mpr ⟨mem_univ _, hfx⟩, hyx⟩
    · refine Finset.sum_congr rfl fun y _ => by rw [hout y, mul_one]
  have ha_pos : 0 < a := by linarith
  have h11a_pos : 0 < 11 - a := by norm_num [M] at ha_lt; linarith
  have hM1_pos : 0 < M - 1 := by norm_num [M]
  let κ : ℝ := (10 - a) / a
  let δ : ℝ := 1 / (11 - a)
  let η : ℝ := 2 * κ * δ + δ ^ 2
  have hκ_lo : 51 / 100 < κ := by
    rw [lt_div_iff₀ ha_pos]; norm_num [M] at ha_lt; linarith
  have hκ_hi : κ < 1 := by rw [div_lt_one ha_pos]; linarith
  have hδ_pos : 0 < δ := one_div_pos.mpr h11a_pos
  have hη_pos : 0 < η := by positivity
  have hY2_int : ∑ x ∈ A₁, μ x * EvenCount A f μ 2 x ≤ a ^ 2 / 2 := by
    have hpc := pair_count hirr hcyc (fun v => le_of_lt (hpos v)) A₁ A₁ (i := 4) (j := 4) (by omega)
    have hrew : ∀ x ∈ A₁, ∑ y ∈ Ball A 4 x ∩ A₁, μ y = EvenCount A f μ 2 x := by
      intro x hx
      have hfx : f x = b₁ := (mem_filter.mp hx).2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [A₁, hfx]
    have hsum_eq : ∑ x ∈ A₁, μ x * ∑ y ∈ Ball A 4 x ∩ A₁, μ y =
        ∑ x ∈ A₁, μ x * EvenCount A f μ 2 x :=
      Finset.sum_congr rfl fun x hx => by rw [hrew x hx]
    rw [hsum_eq] at hpc
    linarith
  have hint4 : 2 * (κ + 2) * b - κ ^ 2 * a - η / (M - 1) * (a ^ 2 / 2 - 2 * a) ≤ b ^ 2 := by
    have h1 := Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (g10_cl4_point A f μ b₁ hirr hbip hpos hout hcyc hprop hcl3 ha_lt x hx)
        (le_of_lt (hpos x))
    have h2 : ∑ x ∈ A₁, μ x * (2 * (κ + 2) * p x - κ ^ 2 - η * (EvenCount A f μ 2 x - 2) / (M - 1)) =
        2 * (κ + 2) * (∑ x ∈ A₁, μ x * p x) - κ ^ 2 * a -
          η / (M - 1) * ((∑ x ∈ A₁, μ x * EvenCount A f μ 2 x) - 2 * a) := by
      simp only [a, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h2, hsum_p] at h1
    have h3 : η / (M - 1) * ((∑ x ∈ A₁, μ x * EvenCount A f μ 2 x) - 2 * a) ≤
        η / (M - 1) * (a ^ 2 / 2 - 2 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (le_of_lt hη_pos) (le_of_lt hM1_pos))
    linarith
  exact g10_final_contradiction a b hsum_lt hb_ge_M hcl3 ha_lt hint4

private lemma girth_ten_strong :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (A : V → V → Prop) (f : V → Bool) (μ : V → ℝ),
        (∀ i, ¬ A i i) → (∀ u v, A u v → f u ≠ f v) →
        (∀ v, 0 < μ v) → (∀ v, 1 ≤ ∑ u ∈ Out A v, μ u) →
        (∀ k, 2 ≤ k → k < 10 → ¬ Cycle A k) →
        (10 : ℝ) ≤ ∑ v : V, μ v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ hcard A f μ hirr hbip hpos hout hcyc
    obtain ⟨F, ν, hFne, hνpos, hνout, hνle⟩ :=
      Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound.1 V A μ hirr hpos hout
    by_cases hFtop : F = Finset.univ
    · subst hFtop
      have hνout' : ∀ v : V, ∑ u ∈ Out A v, ν u = 1 := by
        intro v
        have := hνout v (mem_univ v)
        rwa [Finset.inter_univ] at this
      have hprop : ProperSubgraphBound A 5 := by
        intro G hGne hGtop ν' hν'pos hν'out
        let W := { v : V // v ∈ G }
        have : Nonempty W := let ⟨x, hx⟩ := hGne; ⟨⟨x, hx⟩⟩
        have hlt_card : Fintype.card W < n := by
          rw [Fintype.card_coe, ← hcard]
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hGtop)
        let AW : W → W → Prop := fun u v => A u.1 v.1
        let fW : W → Bool := fun u => f u.1
        let νW : W → ℝ := fun u => ν' u.1
        have hAW_out : ∀ u : W, 1 ≤ ∑ v ∈ Out AW u, νW v := by
          intro u
          have heq : ∑ v ∈ Out AW u, νW v = ∑ v ∈ Out A u.1 ∩ G, ν' v := by
            refine Finset.sum_nbij (fun v : W => v.1) ?_
              (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
            · intro v hv
              simp only [Out, AW, mem_filter, mem_univ, true_and, mem_inter] at hv ⊢
              exact ⟨hv, v.2⟩
            · intro v hv
              simp only [Finset.mem_coe, Out, mem_inter, mem_filter, mem_univ, true_and] at hv
              exact ⟨⟨v, hv.2⟩, by simp [Out, AW, hv.1], rfl⟩
          rw [heq]
          exact hν'out u.1 u.2
        have hAW_cyc : ∀ k, 2 ≤ k → k < 10 → ¬ Cycle AW k := by
          intro k hk2 hk10 ⟨g, hginj, hga⟩
          exact hcyc k hk2 hk10 ⟨fun i => (g i).1, fun i j h => hginj (Subtype.ext h), hga⟩
        have hres := ih (Fintype.card W) hlt_card W rfl AW fW νW
          (fun u => hirr u.1) (fun u v h => hbip u.1 v.1 h)
          (fun u => hν'pos u.1 u.2) hAW_out hAW_cyc
        have htot : ∑ u : W, νW u = ∑ v ∈ G, ν' v :=
          Finset.sum_nbij (fun u : W => u.1) (fun u _ => u.2)
            (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hv⟩, mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        norm_num at hres ⊢
        linarith
      have hcore := girth_ten_core A f ν hirr hbip (fun v => hνpos v (mem_univ v)) hνout' hcyc hprop
      linarith
    · let W := { v : V // v ∈ F }
      have : Nonempty W := let ⟨x, hx⟩ := hFne; ⟨⟨x, hx⟩⟩
      have hlt_card : Fintype.card W < n := by
        rw [Fintype.card_coe, ← hcard]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hFtop)
      let AW : W → W → Prop := fun u v => A u.1 v.1
      let fW : W → Bool := fun u => f u.1
      let νW : W → ℝ := fun u => ν u.1
      have hAW_out : ∀ u : W, 1 ≤ ∑ v ∈ Out AW u, νW v := by
        intro u
        have heq : ∑ v ∈ Out AW u, νW v = ∑ v ∈ Out A u.1 ∩ F, ν v := by
          refine Finset.sum_nbij (fun v : W => v.1) ?_
            (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
          · intro v hv
            simp only [Out, AW, mem_filter, mem_univ, true_and, mem_inter] at hv ⊢
            exact ⟨hv, v.2⟩
          · intro v hv
            simp only [Finset.mem_coe, Out, mem_inter, mem_filter, mem_univ, true_and] at hv
            exact ⟨⟨v, hv.2⟩, by simp [Out, AW, hv.1], rfl⟩
        rw [heq]
        have h1 : ∑ v ∈ Out A u.1 ∩ F, ν v = 1 := hνout u.1 u.2
        linarith
      have hAW_cyc : ∀ k, 2 ≤ k → k < 10 → ¬ Cycle AW k := by
        intro k hk2 hk10 ⟨g, hginj, hga⟩
        exact hcyc k hk2 hk10 ⟨fun i => (g i).1, fun i j h => hginj (Subtype.ext h), hga⟩
      have hres := ih (Fintype.card W) hlt_card W rfl AW fW νW
        (fun u => hirr u.1) (fun u v h => hbip u.1 v.1 h)
        (fun u => hνpos u.1 u.2) hAW_out hAW_cyc
      have htot : ∑ u : W, νW u = ∑ v ∈ F, ν v :=
        Finset.sum_nbij (fun u : W => u.1) (fun u _ => u.2)
          (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hv⟩, mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      linarith

end BipartiteGirth10

theorem Conjectures.CaccettaHaggkvist.BipartiteProjectionThinLayersAndGirthTen : (by
  classical
  let T : ℕ → ℝ := fun m => match m with
    | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
    | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
    | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
    | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
    | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
    | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
    | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
    | _ => 17 / 20 * (m : ℝ)
  exact
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ (A : Rel) (f : V → Bool) (μ : V → ℝ) (m : ℕ),
        (∀ i, ¬ A i i) → (∀ u v, A u v → f u ≠ f v) →
        (∀ v, 0 < μ v) → (∀ v, 1 ≤ ∑ u ∈ Out A v, μ u) →
        (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5) →
        (∀ k, 2 ≤ k → k < 2 * m → ¬ Cycle A k) →
        (2 * m : ℝ) ≤ ∑ v : V, μ v) ∧
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ (A : Rel) (f : V → Bool) (μ : V → ℝ) (F : Finset V) (b : Bool) (σ : ℝ) (m : ℕ),
        (∀ i, ¬ A i i) → (∀ u v, A u v → f u ≠ f v) →
        (∀ v, 0 < μ v) → 0 < σ → 4 ≤ m →
        (∀ k, 2 ≤ k → k < 2 * m → ¬ Cycle A k) →
        let U : Finset V := Finset.univ.filter (fun v => f v = b)
        (F ∩ U).Nonempty →
        (∀ x ∈ F ∩ U, ∃ y ∈ F, A x y ∧ σ ≤ ∑ z ∈ Out A y ∩ F, μ z) →
        T m * σ ≤ ∑ v ∈ F ∩ U, μ v) ∧
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Walk : Rel → ℕ → V → V → Prop := fun A k u v =>
        ∃ w : ℕ → V, w 0 = u ∧ w k = v ∧ ∀ j < k, A (w j) (w (j + 1))
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Ball : Rel → ℕ → V → Finset V := fun A k x =>
        Finset.univ.filter (fun u => u ≠ x ∧ ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk A j x u)
      let Layer : Rel → ℕ → V → Finset V := fun A k x =>
        Ball A k x \ Ball A (k - 1) x
      let OddCount : Rel → (V → Bool) → (V → ℝ) → ℕ → V → ℝ := fun A f μ i x =>
        ∑ u ∈ (Ball A (2 * i - 1) x).filter (fun u => f u ≠ f x), μ u
      let EvenCount : Rel → (V → Bool) → (V → ℝ) → ℕ → V → ℝ := fun A f μ i x =>
        ∑ u ∈ (Ball A (2 * i) x).filter (fun u => f u = f x), μ u
      let ProperSubgraphBound : Rel → ℕ → Prop := fun A m =>
        ∀ (F : Finset V), F.Nonempty → F ≠ Finset.univ →
          ∀ ν : V → ℝ, (∀ v ∈ F, 0 < ν v) →
            (∀ v ∈ F, 1 ≤ ∑ u ∈ Out A v ∩ F, ν u) →
            (2 * m : ℝ) ≤ ∑ v ∈ F, ν v
      ∀ (A : Rel) (f : V → Bool) (μ : V → ℝ) (m : ℕ),
        (∀ i, ¬ A i i) → (∀ u v, A u v → f u ≠ f v) →
        (∀ v, 0 < μ v) → (∀ v, 1 ≤ ∑ u ∈ Out A v, μ u) →
        4 ≤ m → (∀ k, 2 ≤ k → k < 2 * m → ¬ Cycle A k) →
        ProperSubgraphBound A m →
        (∀ (x : V) (i : ℕ), 2 ≤ i → i ≤ m →
          let θ : ℝ := ∑ u ∈ Layer A (2 * i - 1) x, μ u
          θ < 1 →
          T m ≤ EvenCount A f μ (i - 1) x ∧
          (2 * m : ℝ) ≤ EvenCount A f μ (i - 1) x + OddCount A f μ (i - 1) x / (1 - θ)) ∧
        (∀ (x : V) (i : ℕ), 2 ≤ i → i ≤ m - 1 →
          let θ : ℝ := ∑ u ∈ Layer A (2 * i) x, μ u
          θ < 1 →
          T m ≤ OddCount A f μ i x ∧
          (2 * m : ℝ) ≤ OddCount A f μ i x + EvenCount A f μ (i - 1) x / (1 - θ)))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ R O C A f μ m hirr hbip hpos hout hm hcyc
    rcases hm with rfl | rfl | rfl | rfl
    · simpa using BipartiteGirth10.small_m1 A f μ hbip hpos hout
    · norm_num
      exact BipartiteGirth10.small_m2 A f μ hirr hbip hpos hout hcyc
    · norm_num
      exact BipartiteGirth10.small_m3 A f μ hirr hbip hpos hout hcyc
    · norm_num
      exact BipartiteGirth10.girth_ten_strong (Fintype.card V) V rfl A f μ
        hirr hbip hpos hout hcyc
  · intro V _ _ R O C A f μ F b σ m hirr hbip hpos hσ hm hcyc U hne hstep
    exact BipartiteGirth10.bipartite_projection A f μ F b σ m hirr hbip hpos hσ hm hcyc hne hstep
  · intro V _ _ R O W C B L OC EC PSB A f μ m hirr hbip hpos hout hm hcyc hprop
    refine ⟨?_, ?_⟩
    · intro x i hi2 him θ hθ
      exact BipartiteGirth10.thin_layers_odd A f μ m hirr hbip hpos hout hm hcyc hprop x i hi2 him hθ
    · intro x i hi2 him θ hθ
      exact BipartiteGirth10.thin_layers_even A f μ m hirr hbip hpos hout hm hcyc hprop x i hi2 him hθ
