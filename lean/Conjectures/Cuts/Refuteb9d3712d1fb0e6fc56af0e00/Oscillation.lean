import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Walks

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `DRMacIver/topology-by-example`, revision
`efd557876521406d1626d8a613a3560d210baf39`, ported to version 4.36.0 for
`Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00`.
-/

open Set Order

namespace Refute336HL

/-! ### Lists -/

section Lists

variable {s t s' t' : Ω → ℕ}

/-- `oscList` depends only on the values of `s` and `t` on the list. -/
theorem oscList_congr {l : List Ω} (hs : ∀ x ∈ l, s' x = s x) (ht : ∀ x ∈ l, t' x = t x) :
    oscList s' t' l = oscList s t l := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases r with
    | nil => rfl
    | cons y r =>
      simp only [List.mem_cons, forall_eq_or_imp] at hs ht
      rw [oscList, oscList, hs.1, ht.1, hs.2.1, ht.2.1,
        ih (by simpa using hs.2) (by simpa using ht.2)]

/-- No oscillation along a list on which `s ≤ t` everywhere. -/
theorem oscList_eq_zero_of_le {l : List Ω} (h : ∀ x ∈ l, s x ≤ t x) : oscList s t l = 0 := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases r with
    | nil => rfl
    | cons y r =>
      simp only [List.mem_cons, forall_eq_or_imp] at h
      rw [oscList, ih (by simpa using h.2)]
      simp [not_lt.2 h.2.1]

/-- No oscillation along a list on which `t < s` everywhere. -/
theorem oscList_eq_zero_of_lt {l : List Ω} (h : ∀ x ∈ l, t x < s x) : oscList s t l = 0 := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases r with
    | nil => rfl
    | cons y r =>
      simp only [List.mem_cons, forall_eq_or_imp] at h
      rw [oscList, ih (by simpa using h.2)]
      simp [not_le.2 h.1]

/-- A junction whose left point has `t < s` is not counted. -/
theorem oscList_append_of_last_gt {l₁ : List Ω} (l₂ : List Ω)
    (h : ∀ x, l₁.getLast? = some x → t x < s x) :
    oscList s t (l₁ ++ l₂) = oscList s t l₁ + oscList s t l₂ := by
  cases l₂ with
  | nil => simp [oscList]
  | cons y r =>
    rw [oscList_append]
    cases hx : l₁.getLast? with
    | none => simp
    | some x => simp [(h x hx).not_ge]

/-- A junction from a point with `s ≤ t` to a point with `t < s` is counted once. -/
theorem oscList_append_of_last_le {l₁ : List Ω} {x y : Ω} (r : List Ω)
    (hx : l₁.getLast? = some x) (hxst : s x ≤ t x) (hy : t y < s y) :
    oscList s t (l₁ ++ y :: r) = oscList s t l₁ + oscList s t (y :: r) + 1 := by
  rw [oscList_append, hx]
  simp [hxst, hy]

/-- The last element of a sorted finset is its maximum. -/
theorem getLast?_sort {S : Finset Ω} {x : Ω} (h : (S.sort (· ≤ ·)).getLast? = some x) :
    x ∈ S ∧ ∀ y ∈ S, y ≤ x := by
  refine ⟨by simpa using List.mem_of_getLast? h, fun y hy ↦ ?_⟩
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 h
  have hp := Finset.pairwise_sort S (· ≤ ·)
  have hy' : y ∈ S.sort (· ≤ ·) := by simpa using hy
  rw [hys] at hp hy'
  rcases List.mem_append.1 hy' with hy' | hy'
  · exact (List.pairwise_append.1 hp).2.2 y hy' x (by simp)
  · rw [List.mem_singleton.1 hy']

end Lists

/-! ### Ordinals and the lower trace -/

/-- A finite set below a limit `δ` lies strictly below some `γ < δ`. -/
theorem exists_gt_of_finite {δ : Ω} (hδ : IsSuccLimit δ) {S : Set Ω} (hS : S.Finite)
    (hSδ : ∀ x ∈ S, x < δ) : ∃ γ < δ, ∀ x ∈ S, x < γ := by
  obtain ⟨β, hβ, hSβ⟩ := OmegaOne.exists_lt_forall_le_of_finite hδ.bot_lt hS hSδ
  exact ⟨succ β, hδ.succ_lt hβ, fun x hx ↦ lt_succ_of_le (hSβ x hx)⟩

/-- The field `lt` of `LowerTraceAxioms`, in the form used here. -/
theorem LowerTraceAxioms.lt_of_mem {L : Ω → Ω → Finset Ω} (hL : LowerTraceAxioms L)
    {α β ξ : Ω} (hα : ⊥ < α) (hξ : ξ ∈ L α β) : ξ < α :=
  hL.lt α β hα ξ hξ

/-- For `δ ≤ β`, `e β` and `e δ` differ only at finitely many points below `δ`. -/
theorem CoherentFTO.finite_ne' {e : Ω → Ω → ℕ} (he : CoherentFTO e) {δ β : Ω} (h : δ ≤ β) :
    {ξ | ξ < δ ∧ e β ξ ≠ e δ ξ}.Finite := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · exact he.finite_ne β δ h

/-! ### Parameters for the reflection arguments -/

/-- Parameters `(θ, γ, n, f, g, s)` for the reflection arguments: `f` a tuple and `g` a single
restriction to `θ`, and `s` a finite set below `θ`. -/
abbrev Param (k : ℕ) := Ω × Ω × ℕ × (Fin k → Ω → ℕ) × (Ω → ℕ) × Finset Ω

/-- A parameter is valid if its functions are restrictions to `θ` and its finite set lies
below `θ`. -/
def ParamValid (e : Ω → Ω → ℕ) {k : ℕ} (p : Param k) : Prop :=
  (∀ i, p.2.2.2.1 i ∈ range (restr e p.1)) ∧ p.2.2.2.2.1 ∈ range (restr e p.1) ∧
    ∀ x ∈ p.2.2.2.2.2, x < p.1

/-- The rank of a parameter. -/
noncomputable def paramRank {k : ℕ} (p : Param k) : Ω := max p.1 p.2.1

/-- There are countably many finite sets of ordinals below `θ`. -/
theorem countable_finset_lt (θ : Ω) : {s : Finset Ω | ∀ x ∈ s, x < θ}.Countable :=
  ((countable_ofPred_finite_subset (OmegaOne.countable_Iio θ)).preimage
    Finset.coe_injective).mono fun s hs ↦
      show (s : Set Ω).Finite ∧ (s : Set Ω) ⊆ Iio θ from ⟨s.finite_toSet, fun x hx ↦ hs x hx⟩

/-- Valid parameters of rank at most `ν` form a countable set. -/
theorem countable_param {e : Ω → Ω → ℕ} (he : CoherentFTO e) {k : ℕ} (ν : Ω) :
    {p : Param k | ParamValid e p ∧ paramRank p ≤ ν}.Countable := by
  refine ((OmegaOne.countable_Iic ν).biUnion fun θ _ ↦
    (countable_singleton θ).prod ((OmegaOne.countable_Iic ν).prod (countable_univ.prod
      ((countable_pi fun _ ↦ countable_range_restr he θ).prod
        ((countable_range_restr he θ).prod (countable_finset_lt θ)))))).mono ?_
  rintro ⟨θ, γ, n, f, g, s⟩ ⟨⟨hf, hg, hs⟩, hr⟩
  simp only [paramRank, max_le_iff] at hr
  exact mem_biUnion (x := θ) hr.1 ⟨rfl, hr.2, trivial, hf, hg, hs⟩

/-- `reflect_unbounded` for valid parameters. -/
theorem reflect_unbounded_param {e : Ω → Ω → ℕ} (he : CoherentFTO e) {k : ℕ}
    (D : Param k → Set Ω) :
    ∃ F : Ω → Set Ω, (∀ ν, (F ν).Countable) ∧
      ∀ δ, ClosedUnder F δ → ∀ p, ParamValid e p → paramRank p < δ → δ ∈ D p →
        ¬BddAbove (D p) := by
  obtain ⟨F, hF, h⟩ := reflect_unbounded (P := {p : Param k // ParamValid e p})
    (fun q ↦ paramRank q.val)
    (fun ν ↦ ((countable_param he ν).preimage Subtype.val_injective).mono
      fun q hq ↦ show ParamValid e q.val ∧ paramRank q.val ≤ ν from ⟨q.property, hq⟩)
    (fun q ↦ D q.val)
  exact ⟨F, hF, fun δ hδ p hp ↦ h δ hδ ⟨p, hp⟩⟩

/-- A restriction lies in the range of the restriction map. -/
theorem restr_mem_range (e : Ω → Ω → ℕ) (θ β : Ω) : restr e θ β ∈ range (restr e θ) :=
  ⟨β, rfl⟩

/-- Equal restrictions to `θ` agree below `θ`. -/
theorem eq_of_restr_eq {e : Ω → Ω → ℕ} {θ β β' ξ : Ω} (h : restr e θ β' = restr e θ β)
    (hξ : ξ < θ) : e β' ξ = e β ξ := by
  have := congrFun h ξ
  simpa [restr, hξ] using this

variable (e : Ω → Ω → ℕ) (L : Ω → Ω → Finset Ω) {k : ℕ} (A : Set (Fin k → Ω)) (B : Set Ω)

/-- Agreement of `e β'` with `e β` up to and including the top of `L δ b`. -/
def AgreeUpTo (δ b β β' : Ω) : Prop := ∀ ξ, (∃ x ∈ L δ b, ξ ≤ x) → e β' ξ = e β ξ

/-- Moore's Lemma 4.2, relation `=`, at `δ` (case `l = 1`, without `μ`). -/
def StepEq (δ : Ω) : Prop :=
  ∀ a ∈ A, (∀ i, δ ≤ a i) → ∀ b ∈ B, δ ≤ b →
    ∃ a' ∈ A, (∀ i, δ ≤ a' i) ∧ ∃ b' ∈ B, δ ≤ b' ∧
      (∀ i, AgreeUpTo e L δ b (a i) (a' i)) ∧ AgreeUpTo e L δ b b b' ∧
      ∃ Lp : Finset Ω, Lp.Nonempty ∧ (∀ x ∈ L δ b, ∀ y ∈ Lp, x < y) ∧
        L δ b' = L δ b ∪ Lp ∧ ∀ ξ ∈ Lp, ∀ i, e (a' i) ξ = e b' ξ

/-- Moore's Lemma 4.2, relation `>`, at `δ`. -/
def StepGt (δ : Ω) : Prop :=
  ∀ a ∈ A, (∀ i, δ ≤ a i) → ∀ b ∈ B, δ ≤ b →
    ∃ a' ∈ A, (∀ i, δ ≤ a' i) ∧ ∃ b' ∈ B, δ ≤ b' ∧
      (∀ i, AgreeUpTo e L δ b (a i) (a' i)) ∧ AgreeUpTo e L δ b b b' ∧
      ∃ Lp : Finset Ω, Lp.Nonempty ∧ (∀ x ∈ L δ b, ∀ y ∈ Lp, x < y) ∧
        L δ b' = L δ b ∪ Lp ∧ ∀ ξ ∈ Lp, ∀ i, e b' ξ < e (a' i) ξ

/-- The `=` step at a closed limit `δ`. -/
theorem exists_stepEq (he : CoherentFTO e) (hL : LowerTraceAxioms L) :
    ∃ F : Ω → Set Ω, (∀ ν, (F ν).Countable) ∧
      ∀ δ, IsSuccLimit δ → ClosedUnder F δ → StepEq e L A B δ := by
  obtain ⟨F, hF, h⟩ := reflect_unbounded_param he (k := k) fun p ↦
    {δ' | ∃ a' ∈ A, (∀ i, δ' ≤ a' i) ∧ ∃ b' ∈ B, δ' ≤ b' ∧
      (∀ i, restr e p.1 (a' i) = p.2.2.2.1 i) ∧ restr e p.1 b' = p.2.2.2.2.1 ∧
      L δ' b' = p.2.2.2.2.2 ∧ (∀ ξ, p.2.1 < ξ → ξ < δ' → ∀ x ∈ L ξ δ', p.1 < x) ∧
      ∀ i ξ, p.1 < ξ → ξ < δ' → e (a' i) ξ = e b' ξ}
  refine ⟨F, hF, fun δ hδ hcl a ha haδ b hb hbδ ↦ ?_⟩
  have hδ0 : ⊥ < δ := hδ.bot_lt
  -- a bound `γ₀ < δ` above `L δ b` and above the disagreements of `e (a i)`, `e b` with `e δ`
  obtain ⟨γ₀, hγ₀δ, hγ₀⟩ := exists_gt_of_finite hδ
    (S := (⋃ i, {ξ | ξ < δ ∧ e (a i) ξ ≠ e δ ξ}) ∪ {ξ | ξ < δ ∧ e b ξ ≠ e δ ξ} ∪ ↑(L δ b))
    (((finite_iUnion fun i ↦ he.finite_ne' (haδ i)).union (he.finite_ne' hbδ)).union
      (L δ b).finite_toSet)
    (by
      rintro x ((hx | hx) | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact hi.1
      · exact hx.1
      · exact hL.lt_of_mem hδ0 hx)
  obtain ⟨γ, hγδ, hγ⟩ := hL.limit δ hδ γ₀ hγ₀δ
  have hLb : ∀ x ∈ L δ b, x < γ₀ := fun x hx ↦ hγ₀ x (Or.inr hx)
  have hagree : ∀ i ξ, γ₀ < ξ → ξ < δ → e (a i) ξ = e b ξ := by
    intro i ξ h1 h2
    have h3 : e (a i) ξ = e δ ξ := by
      by_contra hne
      exact lt_asymm h1 (hγ₀ ξ (Or.inl (Or.inl (mem_iUnion.2 ⟨i, h2, hne⟩))))
    have h4 : e b ξ = e δ ξ := by
      by_contra hne
      exact lt_asymm h1 (hγ₀ ξ (Or.inl (Or.inr ⟨h2, hne⟩)))
    rw [h3, h4]
  set p : Param k := (γ₀, γ, 0, fun i ↦ restr e γ₀ (a i), restr e γ₀ b, L δ b)
  have hp : ParamValid e p :=
    ⟨fun i ↦ restr_mem_range e γ₀ (a i), restr_mem_range e γ₀ b, hLb⟩
  have hunb := h δ hcl p hp (max_lt hγ₀δ hγδ)
    ⟨a, ha, haδ, b, hb, hbδ, fun i ↦ rfl, rfl, rfl, hγ, hagree⟩
  obtain ⟨δ', ⟨a', ha', ha'δ', b', hb', hb'δ', hra', hrb', hLb', hlim', hag'⟩, hδδ'⟩ :=
    not_bddAbove_iff.1 hunb δ
  have hLp : ∀ x ∈ L δ δ', γ₀ < x ∧ x < δ := fun x hx ↦
    ⟨hlim' δ hγδ hδδ' x hx, hL.lt_of_mem hδ0 hx⟩
  have hcat : L δ b' = L δ b ∪ L δ δ' := by
    rw [hL.concat δ δ' b' hδδ'.le hb'δ' (fun x hx y hy ↦ ?_), Finset.union_comm, hLb']
    rw [hLb'] at hx
    exact (hLb x hx).trans (hLp y hy).1
  refine ⟨a', ha', fun i ↦ hδδ'.le.trans (ha'δ' i), b', hb', hδδ'.le.trans hb'δ',
    fun i ξ ⟨x, hx, hξx⟩ ↦ eq_of_restr_eq (hra' i) (hξx.trans_lt (hLb x hx)),
    fun ξ ⟨x, hx, hξx⟩ ↦ eq_of_restr_eq hrb' (hξx.trans_lt (hLb x hx)),
    L δ δ', hL.nonempty δ δ' hδ0 hδδ', fun x hx y hy ↦ (hLb x hx).trans (hLp y hy).1, hcat,
    fun ξ hξ i ↦ hag' i ξ (hLp ξ hξ).1 ((hLp ξ hξ).2.trans hδδ')⟩

/-- The `>` step: needs `δ` to be a limit of closed limits (the set `E` of Moore's proof). -/
theorem exists_stepGt (he : CoherentFTO e) (hL : LowerTraceAxioms L) :
    ∃ F : Ω → Set Ω, (∀ ν, (F ν).Countable) ∧
      ∀ δ, IsSuccLimit δ → ClosedUnder F δ →
        (∀ β < δ, ∃ δ', β < δ' ∧ δ' < δ ∧ IsSuccLimit δ' ∧ ClosedUnder F δ') →
        StepGt e L A B δ := by
  obtain ⟨F₁, hF₁, h₁⟩ := reflect_unbounded_param he (k := k) fun p ↦
    {δ' | ∃ a₁ ∈ A, (∀ i, δ' ≤ a₁ i) ∧ (∀ i, restr e p.1 (a₁ i) = p.2.2.2.1 i) ∧
      ∀ i ξ, p.1 ≤ ξ → ξ < δ' → p.2.2.1 < e (a₁ i) ξ}
  obtain ⟨F₂, hF₂, h₂⟩ := reflect_unbounded_param he (k := k) fun p ↦
    {δ' | ∃ b' ∈ B, δ' ≤ b' ∧ restr e p.1 b' = p.2.2.2.2.1 ∧ L δ' b' = p.2.2.2.2.2 ∧
      ∀ ξ, p.2.1 < ξ → ξ < δ' → ∀ x ∈ L ξ δ', p.1 < x}
  -- Moore's Claim 4.3: every limit `ν` closed under `F₁` has the property `E(ν)`
  have hE : ∀ ν, IsSuccLimit ν → ClosedUnder F₁ ν → ∀ a₀ ∈ A, (∀ i, ν ≤ a₀ i) →
      ∀ ν₀ < ν, ∀ ε n, ∃ a₁ ∈ A, (∀ i, ε ≤ a₁ i) ∧
        (∀ i ξ, ξ < ν₀ → e (a₁ i) ξ = e (a₀ i) ξ) ∧ ∀ i ξ, ν ≤ ξ → ξ < ε → n < e (a₁ i) ξ := by
    intro ν hν hcl a₀ ha₀ ha₀ν ν₀ hν₀ ε n
    obtain ⟨ν₁, hν₁ν, hν₁⟩ := exists_gt_of_finite hν
      (S := insert ν₀ (⋃ i, {ξ | ξ < ν ∧ e (a₀ i) ξ ≤ n}))
      ((finite_iUnion fun i ↦ (he.finite_le (a₀ i) n).subset (t := {ξ | ξ < ν ∧ e (a₀ i) ξ ≤ n})
        fun ξ hξ ↦ ⟨hξ.1.trans_le (ha₀ν i), hξ.2⟩).insert ν₀)
      (by
        rintro x (rfl | hx)
        · exact hν₀
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
          exact hi.1)
    have hν₀₁ : ν₀ < ν₁ := hν₁ ν₀ (mem_insert _ _)
    set p : Param k := (ν₁, ⊥, n, fun i ↦ restr e ν₁ (a₀ i), restr e ν₁ ν₁, ∅)
    have hp : ParamValid e p :=
      ⟨fun i ↦ restr_mem_range e ν₁ (a₀ i), restr_mem_range e ν₁ ν₁, by simp [p]⟩
    have hunb := h₁ ν hcl p hp (max_lt hν₁ν hν.bot_lt)
      ⟨a₀, ha₀, ha₀ν, fun i ↦ rfl, fun i ξ h1 h2 ↦ by
        by_contra hle
        exact absurd h1 (not_le.2 (hν₁ ξ (mem_insert_of_mem _
          (mem_iUnion.2 ⟨i, h2, not_lt.1 hle⟩))))⟩
    obtain ⟨δ', ⟨a₁, ha₁, ha₁δ', hra₁, hgt⟩, hεδ'⟩ := not_bddAbove_iff.1 hunb ε
    exact ⟨a₁, ha₁, fun i ↦ hεδ'.le.trans (ha₁δ' i),
      fun i ξ hξ ↦ eq_of_restr_eq (hra₁ i) (hξ.trans hν₀₁),
      fun i ξ h1 h2 ↦ hgt i ξ (hν₁ν.le.trans h1) (h2.trans hεδ')⟩
  refine ⟨F₁ ⊔ F₂, fun ν ↦ (hF₁ ν).union (hF₂ ν), fun δ hδ hcl hcof a ha haδ b hb hbδ ↦ ?_⟩
  have hδ0 : ⊥ < δ := hδ.bot_lt
  obtain ⟨β₀, hβ₀δ, hβ₀⟩ := exists_gt_of_finite hδ (L δ b).finite_toSet
    (fun x hx ↦ hL.lt_of_mem hδ0 hx)
  obtain ⟨γ₀, hβ₀γ₀, hγ₀δ, hγ₀lim, hγ₀cl⟩ := hcof β₀ hβ₀δ
  obtain ⟨γ, hγδ, hγ⟩ := hL.limit δ hδ γ₀ hγ₀δ
  have hLb : ∀ x ∈ L δ b, x < γ₀ := fun x hx ↦ (hβ₀ x hx).trans hβ₀γ₀
  set p : Param k := (γ₀, γ, 0, fun _ ↦ restr e γ₀ γ₀, restr e γ₀ b, L δ b)
  have hp : ParamValid e p :=
    ⟨fun _ ↦ restr_mem_range e γ₀ γ₀, restr_mem_range e γ₀ b, hLb⟩
  have hunb := h₂ δ (closedUnder_union.1 hcl).2 p hp (max_lt hγ₀δ hγδ)
    ⟨b, hb, hbδ, rfl, rfl, hγ⟩
  obtain ⟨δ', ⟨b', hb', hb'δ', hrb', hLb', hlim'⟩, hδδ'⟩ := not_bddAbove_iff.1 hunb δ
  have hLp : ∀ x ∈ L δ δ', γ₀ < x ∧ x < δ := fun x hx ↦
    ⟨hlim' δ hγδ hδδ' x hx, hL.lt_of_mem hδ0 hx⟩
  have hcat : L δ b' = L δ b ∪ L δ δ' := by
    rw [hL.concat δ δ' b' hδδ'.le hb'δ' (fun x hx y hy ↦ ?_), Finset.union_comm, hLb']
    rw [hLb'] at hx
    exact (hLb x hx).trans (hLp y hy).1
  obtain ⟨a', ha', ha'δ, hag, hgt⟩ := hE γ₀ hγ₀lim (closedUnder_union.1 hγ₀cl).1 a ha
    (fun i ↦ hγ₀δ.le.trans (haδ i)) β₀ hβ₀γ₀ δ ((L δ δ').sup (e b'))
  refine ⟨a', ha', ha'δ, b', hb', hδδ'.le.trans hb'δ',
    fun i ξ ⟨x, hx, hξx⟩ ↦ hag i ξ (hξx.trans_lt (hβ₀ x hx)),
    fun ξ ⟨x, hx, hξx⟩ ↦ eq_of_restr_eq hrb' (hξx.trans_lt (hLb x hx)),
    L δ δ', hL.nonempty δ δ' hδ0 hδδ', fun x hx y hy ↦ (hLb x hx).trans (hLp y hy).1, hcat,
    fun ξ hξ i ↦ (Finset.le_sup hξ).trans_lt (hgt i ξ (hLp ξ hξ).1.le (hLp ξ hξ).2)⟩

/-! ### The chain -/

variable {e L} in
/-- Agreement up to a larger trace implies agreement up to a smaller one. -/
theorem AgreeUpTo.mono {δ b b' β β' : Ω} (h : AgreeUpTo e L δ b' β β')
    (hs : L δ b ⊆ L δ b') : AgreeUpTo e L δ b β β' :=
  fun ξ ⟨x, hx, hξ⟩ ↦ h ξ ⟨x, hs hx, hξ⟩

variable {e L} in
/-- Agreement up to the same trace is transitive. -/
theorem AgreeUpTo.trans {δ b β β' β'' : Ω} (h : AgreeUpTo e L δ b β β')
    (h' : AgreeUpTo e L δ b β' β'') : AgreeUpTo e L δ b β β'' :=
  fun ξ hξ ↦ (h' ξ hξ).trans (h ξ hξ)

variable {e L} in
/-- Agreement at a point of the trace. -/
theorem AgreeUpTo.of_mem {δ b β β' ξ : Ω} (h : AgreeUpTo e L δ b β β') (hξ : ξ ∈ L δ b) :
    e β' ξ = e β ξ :=
  h ξ ⟨ξ, hξ, le_rfl⟩

/-- The invariant of a stage of the chain: membership, lying above `δ`, and `e b < e (a i)` at
the top of `L δ b`. -/
def ChainGood (δ : Ω) (a : Fin k → Ω) (b : Ω) : Prop :=
  a ∈ A ∧ (∀ i, δ ≤ a i) ∧ b ∈ B ∧ δ ≤ b ∧
    ∀ i, ∃ x ∈ L δ b, (∀ y ∈ L δ b, y ≤ x) ∧ e b x < e (a i) x

/-- The relation between an earlier stage `(a, b)` and a later stage `(a', b')` of the chain. -/
def ChainRel (δ : Ω) (a : Fin k → Ω) (b : Ω) (a' : Fin k → Ω) (b' : Ω) : Prop :=
  L δ b ⊆ L δ b' ∧ (∀ x ∈ L δ b, ∀ y ∈ L δ b' \ L δ b, x < y) ∧
    (∀ i, AgreeUpTo e L δ b (a i) (a' i)) ∧ AgreeUpTo e L δ b b b'

/-- `ChainRel` is reflexive. -/
theorem chainRel_refl (δ : Ω) (a : Fin k → Ω) (b : Ω) : ChainRel e L δ a b a b :=
  ⟨subset_rfl, fun _ _ _ hy ↦ absurd (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hy).2,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `ChainRel` is transitive. -/
theorem ChainRel.trans {δ b b' b'' : Ω} {a a' a'' : Fin k → Ω} (h : ChainRel e L δ a b a' b')
    (h' : ChainRel e L δ a' b' a'' b'') : ChainRel e L δ a b a'' b'' := by
  obtain ⟨hs, hsep, ha, hb⟩ := h
  obtain ⟨hs', hsep', ha', hb'⟩ := h'
  refine ⟨hs.trans hs', fun x hx y hy ↦ ?_, fun i ↦ (ha i).trans ((ha' i).mono hs),
    hb.trans (hb'.mono hs)⟩
  obtain ⟨hy, hyn⟩ := Finset.mem_sdiff.1 hy
  by_cases hy' : y ∈ L δ b'
  · exact hsep x hx y (Finset.mem_sdiff.2 ⟨hy', hyn⟩)
  · exact hsep' x (hs hx) y (Finset.mem_sdiff.2 ⟨hy, hy'⟩)

/-- After a `>` step, `e b' < e (a' i)` holds at the top of `L δ b'`. -/
theorem exists_max_of_gt {δ b b' : Ω} {a' : Fin k → Ω} {Lp : Finset Ω} (hne : Lp.Nonempty)
    (hsep : ∀ x ∈ L δ b, ∀ y ∈ Lp, x < y) (hcat : L δ b' = L δ b ∪ Lp)
    (hgt : ∀ ξ ∈ Lp, ∀ i, e b' ξ < e (a' i) ξ) :
    ∀ i, ∃ x ∈ L δ b', (∀ y ∈ L δ b', y ≤ x) ∧ e b' x < e (a' i) x := by
  intro i
  obtain ⟨x, hx, hxmax⟩ := Lp.exists_max_image id hne
  refine ⟨x, hcat ▸ Finset.mem_union_right _ hx, fun y hy ↦ ?_, hgt x hx i⟩
  rw [hcat] at hy
  rcases Finset.mem_union.1 hy with hy | hy
  · exact (hsep y hy x hx).le
  · exact hxmax y hy

/-- The first stage of the chain: a `>` step from any members above `δ`. -/
theorem chain_base {δ : Ω} (hGt : StepGt e L A B δ) {a₀ : Fin k → Ω} (ha₀ : a₀ ∈ A)
    (ha₀δ : ∀ i, δ ≤ a₀ i) {b₀ : Ω} (hb₀ : b₀ ∈ B) (hb₀δ : δ ≤ b₀) :
    ∃ a b, ChainGood e L A B δ a b := by
  obtain ⟨a, ha, haδ, b, hb, hbδ, -, -, Lp, hne, hsep, hcat, hgt⟩ :=
    hGt a₀ ha₀ ha₀δ b₀ hb₀ hb₀δ
  exact ⟨a, b, ha, haδ, hb, hbδ, exists_max_of_gt e L hne hsep hcat hgt⟩

/-- The sorted list of a nonempty finset is nonempty. -/
theorem sort_ne_nil {S : Finset Ω} (h : S.Nonempty) : S.sort (· ≤ ·) ≠ [] := by
  obtain ⟨x, hx⟩ := h
  exact List.ne_nil_of_mem ((Finset.mem_sort _).2 hx)

/-- One stage of the chain: an `=` step followed by a `>` step raises the count by one. -/
theorem chain_step {δ : Ω} (hEq : StepEq e L A B δ) (hGt : StepGt e L A B δ)
    {a : Fin k → Ω} {b : Ω} (h : ChainGood e L A B δ a b) :
    ∃ a' b', ChainGood e L A B δ a' b' ∧ ChainRel e L δ a b a' b' ∧
      ∀ i, oscList (e (a' i)) (e b') ((L δ b').sort (· ≤ ·)) =
        oscList (e (a i)) (e b) ((L δ b).sort (· ≤ ·)) + 1 := by
  obtain ⟨ha, haδ, hb, hbδ, hmax⟩ := h
  obtain ⟨a₁, ha₁, ha₁δ, b₁, hb₁, hb₁δ, hag₁, hbg₁, L₁, hL₁ne, hsep₁, hcat₁, heq₁⟩ :=
    hEq a ha haδ b hb hbδ
  obtain ⟨a₂, ha₂, ha₂δ, b₂, hb₂, hb₂δ, hag₂, hbg₂, L₂, hL₂ne, hsep₂, hcat₂, hgt₂⟩ :=
    hGt a₁ ha₁ ha₁δ b₁ hb₁ hb₁δ
  have hsub₁ : L δ b ⊆ L δ b₁ := hcat₁ ▸ Finset.subset_union_left
  have hsub₂ : L δ b₁ ⊆ L δ b₂ := hcat₂ ▸ Finset.subset_union_left
  have hagA : ∀ i, AgreeUpTo e L δ b (a i) (a₂ i) := fun i ↦ (hag₁ i).trans ((hag₂ i).mono hsub₁)
  have hagB : AgreeUpTo e L δ b b b₂ := hbg₁.trans (hbg₂.mono hsub₁)
  have hL₁sub : L₁ ⊆ L δ b₁ := hcat₁ ▸ Finset.subset_union_right
  have hL₁eq : ∀ i, ∀ x ∈ L₁, e (a₂ i) x = e b₂ x := fun i x hx ↦ by
    rw [(hag₂ i).of_mem (hL₁sub hx), hbg₂.of_mem (hL₁sub hx), heq₁ x hx i]
  refine ⟨a₂, b₂, ⟨ha₂, ha₂δ, hb₂, hb₂δ, exists_max_of_gt e L hL₂ne hsep₂ hcat₂ hgt₂⟩,
    ⟨hsub₁.trans hsub₂, fun x hx y hy ↦ ?_, hagA, hagB⟩, fun i ↦ ?_⟩
  · obtain ⟨hy, hyn⟩ := Finset.mem_sdiff.1 hy
    rw [hcat₂, hcat₁] at hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · exact absurd hy hyn
      · exact hsep₁ x hx y hy
    · exact hsep₂ x (hsub₁ hx) y hy
  have hs₂ : ∀ x ∈ L δ b ∪ L₁, ∀ y ∈ L₂, x < y := hcat₁ ▸ hsep₂
  rw [hcat₂, hcat₁, sort_union_of_lt _ _ hs₂, sort_union_of_lt _ _ hsep₁]
  obtain ⟨y₂, r₂, hr₂⟩ := List.exists_cons_of_ne_nil (sort_ne_nil hL₂ne)
  cases hx₁ : (L₁.sort (· ≤ ·)).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hx₁) (sort_ne_nil hL₁ne)
  | some x₁ =>
  have hx₁L : x₁ ∈ L₁ := by simpa using List.mem_of_getLast? hx₁
  have hy₂L : y₂ ∈ L₂ := by
    rw [← Finset.mem_sort (· ≤ ·), hr₂]
    exact List.mem_cons_self
  rw [hr₂, oscList_append_of_last_le r₂ (x := x₁) (by simp [hx₁]) (hL₁eq i x₁ hx₁L).le
      (hgt₂ y₂ hy₂L i),
    oscList_eq_zero_of_lt (l := y₂ :: r₂) (fun x hx ↦ hgt₂ x
      (by rw [← hr₂] at hx; simpa using hx) i),
    oscList_append_of_last_gt _ (fun x hx ↦ ?_),
    oscList_eq_zero_of_le (l := L₁.sort (· ≤ ·)) (fun x hx ↦ (hL₁eq i x (by simpa using hx)).le),
    oscList_congr (s := e (a i)) (t := e b) (fun x hx ↦ (hagA i).of_mem (by simpa using hx))
      (fun x hx ↦ hagB.of_mem (by simpa using hx))]
  obtain ⟨hxL, hxmax⟩ := getLast?_sort hx
  obtain ⟨x', hx'L, hx'max, hx'gt⟩ := hmax i
  have hxx' : x = x' := le_antisymm (hx'max x hxL) (hxmax x' hx'L)
  subst hxx'
  rw [(hagA i).of_mem hxL, hagB.of_mem hxL]
  exact hx'gt

/-- The chain `(a m, b m)` above `δ` (proof of Lemma 4.1, items 1–5). -/
theorem exists_chain {δ : Ω} (hEq : StepEq e L A B δ) (hGt : StepGt e L A B δ)
    (a₀ : Fin k → Ω) (ha₀ : a₀ ∈ A) (ha₀δ : ∀ i, δ ≤ a₀ i) (b₀ : Ω) (hb₀ : b₀ ∈ B)
    (hb₀δ : δ ≤ b₀) (n : ℕ) :
    ∃ (a : Fin (n + 1) → Fin k → Ω) (b : Fin (n + 1) → Ω),
      (∀ m, a m ∈ A ∧ (∀ i, δ ≤ a m i) ∧ b m ∈ B ∧ δ ≤ b m) ∧
      (∀ m m', m ≤ m' → L δ (b m) ⊆ L δ (b m') ∧
        (∀ x ∈ L δ (b m), ∀ y ∈ L δ (b m') \ L δ (b m), x < y)) ∧
      (∀ m m', m ≤ m' → (∀ i, AgreeUpTo e L δ (b m) (a m i) (a m' i)) ∧
        AgreeUpTo e L δ (b m) (b m) (b m')) ∧
      (∀ m i, ∃ x ∈ L δ (b m), (∀ y ∈ L δ (b m), y ≤ x) ∧ e (b m) x < e (a m i) x) ∧
      (∀ m i, oscList (e (a m i)) (e (b m)) ((L δ (b m)).sort (· ≤ ·)) =
        oscList (e (a 0 i)) (e (b 0)) ((L δ (b 0)).sort (· ≤ ·)) + (m : ℕ)) := by
  classical
  have hstep : ∀ p : (Fin k → Ω) × Ω, ∃ q : (Fin k → Ω) × Ω,
      ChainGood e L A B δ p.1 p.2 → ChainGood e L A B δ q.1 q.2 ∧
        ChainRel e L δ p.1 p.2 q.1 q.2 ∧
        ∀ i, oscList (e (q.1 i)) (e q.2) ((L δ q.2).sort (· ≤ ·)) =
          oscList (e (p.1 i)) (e p.2) ((L δ p.2).sort (· ≤ ·)) + 1 := by
    intro p
    by_cases hp : ChainGood e L A B δ p.1 p.2
    · obtain ⟨a', b', h⟩ := chain_step e L A B hEq hGt hp
      exact ⟨(a', b'), fun _ ↦ h⟩
    · exact ⟨p, fun h ↦ absurd h hp⟩
  choose f hf using hstep
  obtain ⟨a', b', hg⟩ := chain_base e L A B hGt ha₀ ha₀δ hb₀ hb₀δ
  set seq : ℕ → (Fin k → Ω) × Ω := fun m ↦ f^[m] (a', b')
  have hsucc : ∀ m, seq (m + 1) = f (seq m) := fun m ↦ Function.iterate_succ_apply' f m _
  have hgood : ∀ m, ChainGood e L A B δ (seq m).1 (seq m).2 := by
    intro m
    induction m with
    | zero => exact hg
    | succ m ih =>
      rw [hsucc]
      exact (hf _ ih).1
  have hrel : ∀ m m', m ≤ m' → ChainRel e L δ (seq m).1 (seq m).2 (seq m').1 (seq m').2 := by
    intro m m' hmm'
    induction m', hmm' using Nat.le_induction with
    | base => exact chainRel_refl e L δ _ _
    | succ m' _ ih =>
      rw [hsucc]
      exact ih.trans e L (hf _ (hgood m')).2.1
  have hcount : ∀ m i,
      oscList (e ((seq m).1 i)) (e (seq m).2) ((L δ (seq m).2).sort (· ≤ ·)) =
        oscList (e ((seq 0).1 i)) (e (seq 0).2) ((L δ (seq 0).2).sort (· ≤ ·)) + m := by
    intro m i
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hsucc, (hf _ (hgood m)).2.2 i, ih]
      omega
  refine ⟨fun m ↦ (seq m).1, fun m ↦ (seq m).2, fun m ↦ ?_, fun m m' h ↦ ?_,
    fun m m' h ↦ ?_, fun m ↦ (hgood m).2.2.2.2, fun m i ↦ hcount m i⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hgood m
    exact ⟨h1, h2, h3, h4⟩
  · exact ⟨(hrel m m' h).1, (hrel m m' h).2.1⟩
  · exact ⟨(hrel m m' h).2.2.1, (hrel m m' h).2.2.2⟩

end Refute336HL
