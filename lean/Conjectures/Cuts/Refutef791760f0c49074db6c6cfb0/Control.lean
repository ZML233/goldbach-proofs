import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Threshold

/- SPDX-License-Identifier: Apache-2.0

Each label has points over it indexed by a maximal family of paths.
High pieces of distinct paths are disjoint. Maximality is used in the opposite
direction to capture any attempted sequence of failures of an open condition.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

def budget (t : Label) (r : ℕ) : ℕ := t.nums (2*r+1)

def slot (t : Label) : ℕ := t.nums 0

theorem steady_budget (r : ℕ) : Steady (fun t => budget t r) := steady_num _
theorem steady_slot : Steady slot := steady_num _

def Similar (t : Label) (r : ℕ) (x y : Label) : Prop :=
  budget x r = budget y r ∧ ∀ i < r, readout x (probes t i) = readout y (probes t i)

theorem Similar.refl (t : Label) (r : ℕ) (x : Label) : Similar t r x x :=
  ⟨rfl, fun _ _ => rfl⟩

theorem Similar.trans_symm {t x y z : Label} {r : ℕ}
    (h : Similar t r x y) (k : Similar t r z y) : Similar t r x z :=
  ⟨h.1.trans k.1.symm, fun i hi => (h.2 i hi).trans (k.2 i hi).symm⟩

theorem steady_similar (t : Label) (r : ℕ) (x : Label) : Steady (Similar t r x) := by
  intro u z h
  have ht : ∀ᶠ n in atTop, ∀ i ∈ Iio r, readout (u n) (probes t i) = readout z (probes t i) :=
    (eventually_all_finite (finite_Iio r)).mpr fun i _ => steady_readout _ h
  filter_upwards [ht, steady_budget r h] with n hn he
  apply propext
  constructor
  · rintro ⟨e,g⟩
    exact ⟨e.trans he, fun i hi => (g i hi).trans (hn i hi)⟩
  · rintro ⟨e,g⟩
    exact ⟨e.trans he.symm, fun i hi => (g i hi).trans (hn i hi).symm⟩

structure Path where
  base : Label
  rank : ℕ → ℕ
  steps : StrictMono rank
  reps : ℕ → Label
  cv : Converges reps base

namespace Path

def piece (a : Path) (r : ℕ) (x : Label) : Prop :=
  ∃ i, a.rank i = r ∧ Similar a.base r (a.reps i) x

theorem own (a : Path) (i : ℕ) : a.piece (a.rank i) (a.reps i) :=
  ⟨i,rfl,Similar.refl _ _ _⟩

theorem piece_steady (a : Path) (r : ℕ) : Steady (a.piece r) := by
  by_cases e : ∃ i, a.rank i = r
  · obtain ⟨i,rfl⟩ := e
    have h : a.piece (a.rank i) = Similar a.base (a.rank i) (a.reps i) := by
      funext x
      apply propext
      constructor
      · rintro ⟨j,hj,h⟩
        exact (a.steps.injective hj) ▸ h
      · exact fun h => ⟨i,rfl,h⟩
    rw [h]
    exact steady_similar _ _ _
  · have h : a.piece r = fun _ => False :=
      funext fun _ => propext ⟨fun ⟨i,hi,_⟩ => e ⟨i,hi⟩, False.elim⟩
    rw [h]
    exact steady_const _

theorem budget_eq {a : Path} {r : ℕ} {x y : Label}
    (hx : a.piece r x) (hy : a.piece r y) : budget x r = budget y r := by
  obtain ⟨i,hi,he⟩ := hx
  obtain ⟨j,hj,hf⟩ := hy
  obtain rfl := a.steps.injective (hi.trans hj.symm)
  exact he.1.symm.trans hf.1

theorem budget_bound (a : Path) (r : ℕ) : ∃ b : ℕ, ∀ x, a.piece r x → budget x r ≤ b := by
  by_cases h : ∃ x, a.piece r x
  · obtain ⟨x,hx⟩ := h
    exact ⟨budget x r, fun _ hy => (budget_eq hy hx).le⟩
  · exact ⟨0, fun y hy => (h ⟨y,hy⟩).elim⟩

theorem near (a : Path) (k : ℕ) : ∀ᶠ r in atTop, ∀ x, a.piece r x → hood a.base k x := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (a.cv.hood k)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (a.rank m)] with r hr hr'
  rintro x ⟨i,hi,e⟩ j hj
  have hmi : m ≤ i := a.steps.le_iff_le.mp (hr'.trans hi.ge)
  exact (e.2 j (lt_of_lt_of_le hj hr)).symm.trans (hm _ hmi j hj)

theorem converge (a : Path) {u : ℕ → Label} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hp : ∀ i, a.piece (r i) (u i)) : Converges u a.base :=
  converges_of_hood fun k => (hr.eventually (a.near k)).mono fun i hi => hi _ (hp i)

/-- Pass from sequential eventuality at a label to uniform control of the pieces. -/
theorem eventually_piece (a : Path) (P : ℕ → Label → Prop)
    (h : ∀ (u : ℕ → Label), Converges u a.base →
      ∀ (r : ℕ → ℕ), Tendsto r atTop atTop → ∀ᶠ i in atTop, P (r i) (u i)) :
    ∀ᶠ r in atTop, ∀ x, a.piece r x → P r x := by
  by_contra hc
  have hn (i : ℕ) : ∃ r, ∃ x, i ≤ r ∧ a.piece r x ∧ ¬ P r x := by
    obtain ⟨r, hir, he⟩ := frequently_atTop.mp (not_eventually.mp hc) i
    push Not at he
    obtain ⟨x,hx,k⟩ := he
    exact ⟨r,x,hir,hx,k⟩
  choose r u hr hp hf using hn
  have ht := tendsto_atTop_mono hr tendsto_id
  obtain ⟨i,hi⟩ := (h u (a.converge ht hp) r ht).exists
  exact hf i hi

theorem eventually_const (a : Path) {α : Type} {S : Label → α} (h : Steady S) :
    ∀ᶠ r in atTop, ∀ x, a.piece r x → S x = S a.base :=
  a.eventually_piece (fun _ x => S x = S a.base) fun _ hu _ _ => h hu

def Apart (a b : Path) : Prop :=
  ∀ᶠ r in atTop, ∀ x, a.piece r x → ¬b.piece r x

theorem Apart.symm {a b : Path} (h : a.Apart b) : b.Apart a :=
  h.mono fun _ hr x e f => hr x f e

theorem Apart.ne {a b : Path} (h : a.Apart b) : a ≠ b := by
  rintro rfl
  obtain ⟨i,hi⟩ := (a.steps.tendsto_atTop.eventually h).exists
  exact hi _ (a.own i) (a.own i)

theorem base_eq {a b : Path} (h : ¬ a.Apart b) : a.base = b.base := by
  have e (i : ℕ) : ∃ r, ∃ x, i ≤ r ∧ a.piece r x ∧ b.piece r x := by
    obtain ⟨r, hir, he⟩ := frequently_atTop.mp (not_eventually.mp h) i
    push Not at he
    obtain ⟨x,hx,k⟩ := he
    exact ⟨r,x,hir,hx,k⟩
  choose r u hr hx hy using e
  have ht := tendsto_atTop_mono hr tendsto_id
  exact (a.converge ht hx).unique (b.converge ht hy)

theorem overlap {a b : Path} (h : ¬a.Apart b) : ∃ i, b.piece (a.rank i) (a.reps i) := by
  obtain ⟨r, hr⟩ := (not_eventually.mp h).exists
  push Not at hr
  obtain ⟨x, ⟨i, rfl, hx⟩, j, hj, hy⟩ := hr
  rw [base_eq h] at hx
  exact ⟨i,j,hj,hy.trans_symm hx⟩

theorem maximal_family : ∃ F : Set Path, Maximal (fun S : Set Path => S.Pairwise Apart) F := by
  apply zorn_subset {S : Set Path | S.Pairwise Apart}
  intro c hc h
  refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
  intro a ha b hb hne
  obtain ⟨s,hs,ha'⟩ := mem_sUnion.mp ha
  obtain ⟨t,ht,hb'⟩ := mem_sUnion.mp hb
  rcases h.total hs ht with hst|hts
  · exact (show t.Pairwise Apart from hc ht) (hst ha') hb' hne
  · exact (show s.Pairwise Apart from hc hs) ha' (hts hb') hne

def family := maximal_family.choose

theorem family_max : Maximal (fun S : Set Path => S.Pairwise Apart) family :=
  maximal_family.choose_spec

theorem captures (a : Path) : ∃ b ∈ family, ¬a.Apart b := by
  by_contra! h
  have e := family_max.2 (show (insert a family).Pairwise Apart from
    family_max.1.insert fun b hb _ => ⟨h b hb, (h b hb).symm⟩) (subset_insert _ _)
  exact (h a (e (mem_insert _ _))).ne rfl

end Path

abbrev Control := ↥Path.family

theorem control_exists (t : Label) : ∃ a : Control, a.val.base = t := by
  let p : Path := ⟨t,id,strictMono_id,fun _ => t,converges_const _⟩
  obtain ⟨b,hb,h⟩ := Path.captures p
  exact ⟨⟨b,hb⟩,(Path.base_eq h).symm⟩

def point (t : Label) := (control_exists t).choose

theorem point_base (t : Label) : (point t).val.base = t := (control_exists t).choose_spec

theorem controls_apart {a b : Control} (h : a ≠ b) : a.val.Apart b.val :=
  Path.family_max.1 a.property b.property (fun e => h (Subtype.ext e))

/-- Choose a subsequence of failures with strictly increasing ranks. -/
theorem select_failures {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {P : ℕ → Prop}
    (h : ∃ᶠ i in atTop, P i) :
    ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧ StrictMono (r ∘ w) ∧ ∀ i, P (w i) := by
  have e (i : ℕ) : ∃ j, i < j ∧ i < r j ∧ P j := by
    obtain ⟨j,hj,h1,h2⟩ := (h.and_eventually ((eventually_gt_atTop i).and
      (hr.eventually (eventually_gt_atTop i)))).exists
    exact ⟨j,h1,h2,hj⟩
  choose v hv using e
  let w : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (v 0) (fun _ j => v (max j (r j)))
  have hw : StrictMono w :=
    strictMono_nat_of_lt_succ fun i => lt_of_le_of_lt (le_max_left _ _) (hv (max (w i) (r (w i)))).1
  refine ⟨w, hw.tendsto_atTop, strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (le_max_right _ _) (hv (max (w i) (r (w i)))).2.1, ?_⟩
  rintro (_|i)
  · exact (hv 0).2.2
  · exact (hv (max (w i) (r (w i)))).2.2

/-- Tests eventually satisfied on every control over t apply to all sequences
converging to t at ranks tending to infinity. -/
theorem catch_all {t : Label} {A : ℕ → Label → Prop}
    (h : ∀ a : Control, a.val.base = t →
      ∀ᶠ r in atTop, ∀ x, a.val.piece r x → A r x)
    {u : ℕ → Label} (hu : Converges u t) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    ∀ᶠ i in atTop, A (r i) (u i) := by
  by_contra he
  obtain ⟨w,hw,hwr,hbad⟩ := select_failures hr (not_eventually.mp he)
  let p : Path := ⟨t,r ∘ w,hwr,u ∘ w,hu.comp hw⟩
  -- Select an actual member of the maximal family with unbounded overlap.
  obtain ⟨a,ha,hpa⟩ := Path.captures p
  have ht : a.base = t := (Path.base_eq hpa).symm
  have ev := h ⟨a,ha⟩ ht
  apply hpa
  filter_upwards [ev] with k hk
  rintro x ⟨i, rfl, hx⟩ ⟨j,hj,hy⟩
  have eq : p.base = a.base := Path.base_eq hpa
  rw [eq] at hx
  exact hbad i (hk _ ⟨j,hj,hy.trans_symm hx⟩)

end CellBound
