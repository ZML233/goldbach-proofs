import Mathlib
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.Common

namespace AntimagicCSE
open Finset Classical SimpleGraph
noncomputable section

/-! ### Part 1: Spiders are Strongly Antimagic (Liu-Lossada Inductive Proof) -/

def addLeafGraph {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b = v
    | some a, none => a = v
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact G.loopless.irrefl a h⟩

lemma attach_pendant_max {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ w : V, 1 ≤ G.degree w)
    (f : Sym2 V → ℕ) (hf : IsStrongLabel G f)
    (v : V) (hv : ∀ w : V, G.degree w ≤ G.degree v → w = v ∨ vsum G f w < vsum G f v) :
    let G' := addLeafGraph G v
    ∃ f' : Sym2 (Option V) → ℕ,
      IsStrongLabel G' f' ∧
      vsum G' f' none = 1 ∧
      (∀ w : V, w ≠ v → vsum G' f' (some w) = vsum G f w + G.degree w) ∧
      vsum G' f' (some v) = vsum G f v + G.degree v + 1 ∧
      (∀ w : V, w ≠ v → G'.degree (some w) = G.degree w) ∧
      G'.degree (some v) = G.degree v + 1 ∧
      G'.degree none = 1 := by
  classical
  let G' := addLeafGraph G v
  let f' : Sym2 (Option V) → ℕ := fun e =>
    if e = s(none, some v) then 1
    else Sym2.lift ⟨fun x y => match x, y with
      | some a, some b => f s(a, b) + 1
      | _, _ => 0, by rintro (_ | a) (_ | b) <;> simp [Sym2.eq_swap]⟩ e
  have hf'_edge : ∀ a b : V, f' s(some a, some b) = f s(a, b) + 1 := by
    intro a b
    have hne : s(some a, some b) ≠ s(none, some v) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Option.some_ne_none a h1
      · exact Option.some_ne_none b h2
    simp [f', hne]
  have hf'_new : f' s(none, some v) = 1 := by simp [f']
  have hcard' : G'.edgeFinset.card = G.edgeFinset.card + 1 := by
    have hmem : s(none, some v) ∈ G'.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]; exact rfl
    rw [← Finset.card_erase_add_one hmem]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => Sym2.map some e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Option.some_ne_none a h1
          · exact Option.some_ne_none b h2
        · rw [SimpleGraph.mem_edgeFinset]; exact he
    · intro e1 _ e2 _ h
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        induction e2 using Sym2.ind with
        | _ a2 b2 =>
          change s(some a1, some b1) = s(some a2, some b2) at h
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h1; cases h2; rfl
          · cases h1; cases h2; exact Sym2.eq_swap
    · intro e he
      obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
      rw [SimpleGraph.mem_edgeFinset] at he'
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with _ | a <;> rcases y with _ | b
        · exact he'.elim
        · have : b = v := he'; subst this; exact (hne rfl).elim
        · have : a = v := he'; subst this; exact (hne Sym2.eq_swap).elim
        · exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr he', rfl⟩
  have hbij : Set.BijOn f' G'.edgeSet (Set.Icc 1 G'.edgeFinset.card) := by
    rw [hcard']
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with _ | a <;> rcases y with _ | b
        · exact he.elim
        · have : b = v := he; subst this; simp [hf'_new]
        · have : a = v := he; subst this; rw [Sym2.eq_swap, hf'_new]; simp
        · rw [hf'_edge]
          have hmem : f s(a, b) ∈ Set.Icc 1 G.edgeFinset.card := hf.1.1 (show s(a, b) ∈ G.edgeSet from he)
          obtain ⟨h1, h2⟩ := hmem
          exact ⟨by omega, by omega⟩
    · intro e1 h1 e2 h2 hEq
      induction e1 using Sym2.ind with
      | _ x1 y1 =>
        induction e2 using Sym2.ind with
        | _ x2 y2 =>
          rcases x1 with _ | a1 <;> rcases y1 with _ | b1 <;> rcases x2 with _ | a2 <;> rcases y2 with _ | b2
          · exact h1.elim
          · exact h1.elim
          · exact h1.elim
          · exact h1.elim
          · exact h2.elim
          · have : b1 = v := h1; have : b2 = v := h2; subst_vars; rfl
          · have : b1 = v := h1; have : a2 = v := h2; subst_vars; exact Sym2.eq_swap
          · have : b1 = v := h1; subst this; rw [hf'_new, hf'_edge] at hEq
            have := (hf.1.1 (show s(a2, b2) ∈ G.edgeSet from h2)).1; omega
          · exact h2.elim
          · have : a1 = v := h1; have : b2 = v := h2; subst_vars; exact Sym2.eq_swap
          · have : a1 = v := h1; have : a2 = v := h2; subst_vars; rfl
          · have : a1 = v := h1; subst this; rw [Sym2.eq_swap, hf'_new, hf'_edge] at hEq
            have := (hf.1.1 (show s(a2, b2) ∈ G.edgeSet from h2)).1; omega
          · exact h2.elim
          · have : b2 = v := h2; subst this; rw [hf'_new, hf'_edge] at hEq
            have := (hf.1.1 (show s(a1, b1) ∈ G.edgeSet from h1)).1; omega
          · have : a2 = v := h2; subst this
            rw [show s(some a2, none) = s(none, some a2) from Sym2.eq_swap, hf'_new, hf'_edge] at hEq
            have := (hf.1.1 (show s(a1, b1) ∈ G.edgeSet from h1)).1; omega
          · rw [hf'_edge, hf'_edge] at hEq
            have heq := hf.1.2.1 (show s(a1, b1) ∈ G.edgeSet from h1)
              (show s(a2, b2) ∈ G.edgeSet from h2) (by omega)
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
    · intro y hy
      obtain ⟨hy1, hyn⟩ := hy
      by_cases hy1' : y = 1
      · subst hy1'; exact ⟨s(none, some v), rfl, hf'_new⟩
      · have hy' : y - 1 ∈ Set.Icc 1 G.edgeFinset.card := ⟨by omega, by omega⟩
        obtain ⟨e, he, hfe⟩ := hf.1.2.2 hy'
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨s(some a, some b), he, ?_⟩
          rw [hf'_edge, hfe]; omega
  -- Compute degrees and vertex sums
  have hdeg_none : G'.degree none = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G'.neighborFinset none = {some v} := by
      ext (_ | b)
      · rw [SimpleGraph.mem_neighborFinset]; simp [G', addLeafGraph]
      · rw [SimpleGraph.mem_neighborFinset]; simp [G', addLeafGraph]
    rw [hset, Finset.card_singleton]
  have hvsum_none : vsum G' f' none = 1 := by
    rw [vsum_eq_sum_neighborFinset]
    have hset : G'.neighborFinset none = {some v} := by
      ext (_ | b)
      · rw [SimpleGraph.mem_neighborFinset]; simp [G', addLeafGraph]
      · rw [SimpleGraph.mem_neighborFinset]; simp [G', addLeafGraph]
    rw [hset, Finset.sum_singleton, hf'_new]
  have hnbr_ne : ∀ w : V, w ≠ v → G'.neighborFinset (some w) = (G.neighborFinset w).image some := by
    intro w hw
    ext (_ | b)
    · rw [SimpleGraph.mem_neighborFinset]; simp [G', addLeafGraph, hw]
    · rw [SimpleGraph.mem_neighborFinset]; simp [G', addLeafGraph, SimpleGraph.mem_neighborFinset]
  have hnbr_v : G'.neighborFinset (some v) = insert none ((G.neighborFinset v).image some) := by
    ext (_ | b)
    · rw [SimpleGraph.mem_neighborFinset]; simp [G', addLeafGraph]
    · rw [SimpleGraph.mem_neighborFinset]; simp [G', addLeafGraph, SimpleGraph.mem_neighborFinset]
  have hdeg_ne : ∀ w : V, w ≠ v → G'.degree (some w) = G.degree w := by
    intro w hw
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_ne w hw,
      Finset.card_image_of_injective _ (Option.some_injective V), SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_v : G'.degree (some v) = G.degree v + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_v,
      Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective V), SimpleGraph.card_neighborFinset_eq_degree]
  have hvsum_ne : ∀ w : V, w ≠ v → vsum G' f' (some w) = vsum G f w + G.degree w := by
    intro w hw
    rw [vsum_eq_sum_neighborFinset, hnbr_ne w hw, Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    simp only [hf'_edge, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree]
    rw [vsum_eq_sum_neighborFinset]
  have hvsum_v : vsum G' f' (some v) = vsum G f v + G.degree v + 1 := by
    rw [vsum_eq_sum_neighborFinset, hnbr_v, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    have hsw : f' s(some v, none) = 1 := by rw [Sym2.eq_swap]; exact hf'_new
    rw [hsw]
    simp only [hf'_edge, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree]
    rw [vsum_eq_sum_neighborFinset]
    omega
  have hvsum_pos : ∀ w : V, 1 ≤ vsum G f w := by
    intro w
    have hpos : 0 < (G.neighborFinset w).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin w
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hu' : G.Adj w u := (G.mem_neighborFinset w u).mp hu
    have h1 : 1 ≤ f s(w, u) := (hf.1.1 (show s(w, u) ∈ G.edgeSet from hu')).1
    rw [vsum_eq_sum_neighborFinset]
    exact le_trans h1 (Finset.single_le_sum (f := fun z => f s(w, z)) (fun _ _ => Nat.zero_le _) hu)
  -- Order preservation on V (stronger: strict order on V is preserved!)
  have hord_V : ∀ x y : V, vsum G f x < vsum G f y → vsum G' f' (some x) < vsum G' f' (some y) := by
    intro x y hxy
    have hdeg_le : G.degree x ≤ G.degree y := by
      by_contra hgt
      have := hf.2.2 y x (by omega)
      omega
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst x; subst y; omega
    · subst x
      rw [hvsum_v, hvsum_ne y hy]
      have hlt_deg : G.degree v < G.degree y := by
        by_contra hle
        rcases hv y (by omega) with rfl | hlt
        · exact hy rfl
        · omega
      omega
    · subst y
      rw [hvsum_ne x hx, hvsum_v]
      omega
    · rw [hvsum_ne x hx, hvsum_ne y hy]
      omega
  have hinj : Function.Injective (vsum G' f') := by
    rintro (_ | x) (_ | y) h
    · rfl
    · rw [hvsum_none] at h
      by_cases hy : y = v
      · subst y; rw [hvsum_v] at h; have := hvsum_pos v; have := hmin v; omega
      · rw [hvsum_ne y hy] at h; have := hvsum_pos y; have := hmin y; omega
    · rw [hvsum_none] at h
      by_cases hx : x = v
      · subst x; rw [hvsum_v] at h; have := hvsum_pos v; have := hmin v; omega
      · rw [hvsum_ne x hx] at h; have := hvsum_pos x; have := hmin x; omega
    · congr 1
      by_contra hne
      have hne_s : vsum G f x ≠ vsum G f y := fun hs => hne (hf.2.1 hs)
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · exact (hord_V x y hlt).ne h
      · exact (hord_V y x hgt).ne h.symm
  have hstrong : ∀ x y : Option V, G'.degree x < G'.degree y → vsum G' f' x < vsum G' f' y := by
    rintro (_ | x) (_ | y) hdeg
    · omega
    · rw [hvsum_none]
      by_cases hy : y = v
      · subst y; rw [hvsum_v]; have := hvsum_pos v; have := hmin v; omega
      · rw [hvsum_ne y hy]; have := hvsum_pos y; have := hmin y; omega
    · rw [hdeg_none] at hdeg
      by_cases hx : x = v
      · subst x; rw [hdeg_v] at hdeg; have := hmin v; omega
      · rw [hdeg_ne x hx] at hdeg; have := hmin x; omega
    · by_cases hx : x = v <;> by_cases hy : y = v
      · subst x; subst y; omega
      · subst x
        rw [hdeg_v, hdeg_ne y hy] at hdeg
        exact hord_V v y (hf.2.2 v y (by omega))
      · subst y
        rw [hdeg_ne x hx, hdeg_v] at hdeg
        rcases hv x (by omega) with rfl | hlt
        · exact (hx rfl).elim
        · exact hord_V x v hlt
      · rw [hdeg_ne x hx, hdeg_ne y hy] at hdeg
        exact hord_V x y (hf.2.2 x y hdeg)
  exact ⟨f', ⟨hbij, hinj, hstrong⟩, hvsum_none, hvsum_ne, hvsum_v, hdeg_ne, hdeg_v, hdeg_none⟩

def attachLeavesGraph {V : Type} (G : SimpleGraph V) (L : Finset V) :
    SimpleGraph (V ⊕ ↥L) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr b => a = b.1
    | Sum.inr a, Sum.inl b => a.1 = b
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact G.loopless.irrefl a h
    · exact h⟩

lemma attach_pendant_upper_leaves {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ w : V, 1 ≤ G.degree w)
    (f : Sym2 V → ℕ) (hf : IsStrongLabel G f)
    (L : Finset V) (hL_leaf : ∀ x ∈ L, G.degree x = 1)
    (hL_upper : ∀ x ∈ L, ∀ y : V, G.degree y = 1 → y ∉ L → vsum G f y < vsum G f x) :
    let H := attachLeavesGraph G L
    ∃ fH : Sym2 (V ⊕ ↥L) → ℕ, IsStrongLabel H fH ∧
      ∀ u : V, (∀ w : V, w ≠ u → vsum G f w < vsum G f u) → 2 ≤ G.degree u →
        ∀ z : V ⊕ ↥L, z ≠ Sum.inl u → vsum H fH z < vsum H fH (Sum.inl u) := by
  classical
  have hmain : ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ w : V, 1 ≤ G.degree w) →
      ∀ (f : Sym2 V → ℕ), IsStrongLabel G f →
      ∀ (L : Finset V), L.card = k →
      (∀ x ∈ L, G.degree x = 1) →
      (∀ x ∈ L, ∀ y : V, G.degree y = 1 → y ∉ L → vsum G f y < vsum G f x) →
      ∃ fH : Sym2 (V ⊕ ↥L) → ℕ, IsStrongLabel (attachLeavesGraph G L) fH ∧
        ∀ u : V, (∀ w : V, w ≠ u → vsum G f w < vsum G f u) → 2 ≤ G.degree u →
          ∀ z : V ⊕ ↥L, z ≠ Sum.inl u →
            vsum (attachLeavesGraph G L) fH z < vsum (attachLeavesGraph G L) fH (Sum.inl u) := by
    intro k
    induction k with
    | zero =>
      intro V _ _ G _ _ f hf L hLcard _ _
      have hLe : L = ∅ := Finset.card_eq_zero.mp hLcard
      let e : G ≃g attachLeavesGraph G L :=
        { toFun := Sum.inl
          invFun := fun x => match x with
            | Sum.inl v => v
            | Sum.inr w => (by rw [hLe] at w; exact (Finset.notMem_empty _ w.2).elim)
          left_inv := fun _ => rfl
          right_inv := by rintro (v | w); rfl; rw [hLe] at w; exact (Finset.notMem_empty _ w.2).elim
          map_rel_iff' := fun {_ _} => Iff.rfl }
      refine ⟨fun x => f (Sym2.map e.symm x), isStrongLabel_of_iso e hf, ?_⟩
      intro u hu _ z hz
      rcases z with w | w
      · have hwu : w ≠ u := fun h => hz (congrArg Sum.inl h)
        have hsum : ∀ x : V, vsum (attachLeavesGraph G L) (fun y => f (Sym2.map e.symm y)) (Sum.inl x) = vsum G f x := by
          intro x
          rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
          refine Finset.sum_bij (fun y _ => e.symm y) ?_ ?_ ?_ ?_
          · rintro (a | a) ha
            · exact (G.mem_neighborFinset x a).mpr ((attachLeavesGraph G L).mem_neighborFinset _ _ |>.mp ha)
            · rw [hLe] at a; exact (Finset.notMem_empty _ a.2).elim
          · rintro (a | a) _ (b | b) _ h
            · exact congrArg Sum.inl h
            · rw [hLe] at b; exact (Finset.notMem_empty _ b.2).elim
            · rw [hLe] at a; exact (Finset.notMem_empty _ a.2).elim
            · rw [hLe] at a; exact (Finset.notMem_empty _ a.2).elim
          · intro a ha
            exact ⟨Sum.inl a, ((attachLeavesGraph G L).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha), rfl⟩
          · rintro (a | a) _; rfl; rw [hLe] at a; exact (Finset.notMem_empty _ a.2).elim
        rw [hsum w, hsum u]
        exact hu w hwu
      · rw [hLe] at w; exact (Finset.notMem_empty _ w.2).elim
    | succ k' ih =>
      intro V _ _ G _ hmin f hf L hLcard hL_leaf hL_upper
      have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvL, hvmax⟩ := Finset.exists_max_image L (vsum G f) hLne
      have hv_deg1 : G.degree v = 1 := hL_leaf v hvL
      have hv_max_all : ∀ w : V, G.degree w ≤ G.degree v → w = v ∨ vsum G f w < vsum G f v := by
        intro w hw
        have hw1 : G.degree w = 1 := by have := hmin w; omega
        by_cases hwe : w = v
        · exact Or.inl hwe
        · right
          by_cases hwL : w ∈ L
          · have hle := hvmax w hwL
            have hne : vsum G f w ≠ vsum G f v := fun h => hwe (hf.2.1 h)
            omega
          · exact hL_upper v hvL w hw1 hwL
      obtain ⟨f', hf', hf'none, hf'ne, hf'v, hdeg'ne, hdeg'v, hdeg'none⟩ :=
        attach_pendant_max G hmin f hf v hv_max_all
      let G' := addLeafGraph G v
      have hmin' : ∀ x : Option V, 1 ≤ G'.degree x := by
        rintro (_ | w)
        · rw [hdeg'none]
        · by_cases hw : w = v
          · subst hw; rw [hdeg'v]; omega
          · rw [hdeg'ne w hw]; exact hmin w
      let L' : Finset (Option V) := (L.erase v).image some
      have hL'card : L'.card = k' := by
        rw [Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_erase_of_mem hvL]; omega
      have hL'_leaf : ∀ x ∈ L', G'.degree x = 1 := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hwv, hwL⟩ := Finset.mem_erase.mp hw
        rw [hdeg'ne w hwv, hL_leaf w hwL]
      have hL'_upper : ∀ x ∈ L', ∀ y : Option V, G'.degree y = 1 → y ∉ L' →
          vsum G' f' y < vsum G' f' x := by
        intro x hx y hydeg hyNot
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hwv, hwL⟩ := Finset.mem_erase.mp hw
        have hsum_pos_w : 1 ≤ vsum G f w := by
          have hpos : 0 < (G.neighborFinset w).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin w
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
          rw [vsum_eq_sum_neighborFinset]
          exact le_trans (hf.1.1 (show s(w, a) ∈ G.edgeSet from (G.mem_neighborFinset _ _).mp ha)).1
            (Finset.single_le_sum (f := fun z => f s(w, z)) (fun _ _ => Nat.zero_le _) ha)
        rcases y with _ | y
        · rw [hf'none, hf'ne w hwv, hL_leaf w hwL]; omega
        · have hyv : y ≠ v := by
            intro h; subst h; rw [hdeg'v, hv_deg1] at hydeg; omega
          have hy_notL : y ∉ L := by
            intro h
            exact hyNot (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyv, h⟩, rfl⟩)
          rw [hdeg'ne y hyv] at hydeg
          rw [hf'ne y hyv, hf'ne w hwv, hydeg, hL_leaf w hwL]
          have := hL_upper w hwL y hydeg hy_notL
          omega
      obtain ⟨fH', hfH', hmax'⟩ := ih (Option V) G' hmin' f' hf' L' hL'card hL'_leaf hL'_upper
      -- Isomorphism between attachLeavesGraph G' L' and attachLeavesGraph G L
      let fwd : Option V ⊕ ↥L' → V ⊕ ↥L := fun x => match x with
        | Sum.inl (some w) => Sum.inl w
        | Sum.inl none => Sum.inr ⟨v, hvL⟩
        | Sum.inr ⟨y, hy⟩ =>
          have hmem : ∃ w ∈ L.erase v, some w = y := Finset.mem_image.mp hy
          Sum.inr ⟨Classical.choose hmem, Finset.mem_of_mem_erase (Classical.choose_spec hmem).1⟩
      let bwd : V ⊕ ↥L → Option V ⊕ ↥L' := fun x => match x with
        | Sum.inl w => Sum.inl (some w)
        | Sum.inr ⟨w, hw⟩ =>
          if h : w = v then Sum.inl none
          else Sum.inr ⟨some w, Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨h, hw⟩, rfl⟩⟩
      have hleft : Function.LeftInverse bwd fwd := by
        rintro ((_ | w) | ⟨y, hy⟩)
        · simp [fwd, bwd]
        · simp [fwd, bwd]
        · simp only [fwd, bwd]
          have hmem : ∃ w ∈ L.erase v, some w = y := Finset.mem_image.mp hy
          have hne : Classical.choose hmem ≠ v := (Finset.mem_erase.mp (Classical.choose_spec hmem).1).1
          rw [dite_eq_right hne]
          congr 1; apply Subtype.ext; exact (Classical.choose_spec hmem).2
      have hright : Function.RightInverse bwd fwd := by
        rintro (w | ⟨w, hw⟩)
        · rfl
        · by_cases h : w = v
          · subst h; simp [bwd, fwd]
          · simp only [bwd, dite_eq_right h, fwd]
            congr 1; apply Subtype.ext
            have hmem : ∃ w' ∈ L.erase v, some w' = some w :=
              Finset.mem_image.mp (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨h, hw⟩, rfl⟩)
            exact Option.some_injective _ (Classical.choose_spec hmem).2
      let e : attachLeavesGraph G' L' ≃g attachLeavesGraph G L :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft
          right_inv := hright
          map_rel_iff' := by
            rintro ((_ | a) | ⟨a, ha⟩) ((_ | b) | ⟨b, hb⟩)
            · simp [fwd, attachLeavesGraph, G', addLeafGraph]
            · simp [fwd, attachLeavesGraph, G', addLeafGraph, eq_comm]
            · simp only [fwd, attachLeavesGraph]
              have hmb : ∃ w ∈ L.erase v, some w = b := Finset.mem_image.mp hb
              have hnb : some (Classical.choose hmb) = b := (Classical.choose_spec hmb).2
              constructor
              · intro h; exact h.elim
              · intro h; exact (Option.some_ne_none _ (hnb.trans h.symm)).elim
            · simp [fwd, attachLeavesGraph, G', addLeafGraph]
            · simp [fwd, attachLeavesGraph, G', addLeafGraph]
            · simp only [fwd, attachLeavesGraph]
              have hmb : ∃ w ∈ L.erase v, some w = b := Finset.mem_image.mp hb
              have hnb : some (Classical.choose hmb) = b := (Classical.choose_spec hmb).2
              constructor
              · intro h; rw [← hnb, h]
              · intro h; rw [← hnb] at h; exact Option.some_injective _ h
            · simp only [fwd, attachLeavesGraph]
              have hma : ∃ w ∈ L.erase v, some w = a := Finset.mem_image.mp ha
              have hna : some (Classical.choose hma) = a := (Classical.choose_spec hma).2
              constructor
              · intro h; exact h.elim
              · intro h; exact (Option.some_ne_none _ (hna.trans h)).elim
            · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph]
              have hma : ∃ w ∈ L.erase v, some w = a := Finset.mem_image.mp ha
              have hna : some (Classical.choose hma) = a := (Classical.choose_spec hma).2
              constructor
              · intro h; rw [← hna, h]
              · intro h; rw [← hna] at h; exact Option.some_injective _ h
            · simp [Equiv.coe_fn_mk, fwd, attachLeavesGraph] }
      refine ⟨fun x => fH' (Sym2.map e.symm x), isStrongLabel_of_iso e hfH', ?_⟩
      intro u hu hdu z hz
      have huv : u ≠ v := by intro h; subst h; omega
      have hu_max' : ∀ w : Option V, w ≠ some u → vsum G' f' w < vsum G' f' (some u) := by
        rintro (_ | w) hw
        · rw [hf'none, hf'ne u huv]
          have hpos : 0 < (G.neighborFinset u).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
          have h1 : 1 ≤ vsum G f u := by
            rw [vsum_eq_sum_neighborFinset]
            exact le_trans (hf.1.1 (show s(u, a) ∈ G.edgeSet from (G.mem_neighborFinset _ _).mp ha)).1
              (Finset.single_le_sum (f := fun z => f s(u, z)) (fun _ _ => Nat.zero_le _) ha)
          omega
        · have hwu : w ≠ u := fun h => hw (congrArg some h)
          by_cases hwv : w = v
          · subst w
            rw [hf'v, hf'ne u huv]
            have := hu v huv.symm
            omega
          · rw [hf'ne w hwv, hf'ne u huv]
            have h1 := hu w hwu
            have h2 : G.degree w ≤ G.degree u := by
              by_contra hgt; have := hf.2.2 u w (by omega); omega
            omega
      have hdeg_u' : 2 ≤ G'.degree (some u) := by rw [hdeg'ne u huv]; exact hdu
      have hlt := hmax' (some u) hu_max' hdeg_u' (e.symm z) (fun h => hz (by
        have h' : e (e.symm z) = e (Sum.inl (some u)) := congrArg e h
        rw [e.apply_symm_apply] at h'
        exact h'))
      -- Transport vsum via e
      have hvsum_tr : ∀ x : V ⊕ ↥L,
          vsum (attachLeavesGraph G L) (fun y => fH' (Sym2.map e.symm y)) x =
          vsum (attachLeavesGraph G' L') fH' (e.symm x) := by
        intro x
        rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
        refine Finset.sum_bij (fun a _ => e.symm a) ?_ ?_ ?_ ?_
        · intro a ha; rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact e.symm.map_adj_iff.mpr ha
        · intro a1 _ a2 _ h; exact e.symm.injective h
        · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb
          exact ⟨e b, ((attachLeavesGraph G L).mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hb), by simp⟩
        · intro a _; rfl
      rw [hvsum_tr z, hvsum_tr (Sum.inl u)]
      exact hlt
  exact hmain L.card V G hmin f hf L rfl hL_leaf hL_upper

def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

lemma pathGraph_base_strong (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : Sym2 (Fin n) → ℕ, IsStrongLabel (pathGraph n) f ∧
      ∀ w : Fin n, w ≠ ⟨n - 2, by omega⟩ →
        vsum (pathGraph n) f w < vsum (pathGraph n) f ⟨n - 2, by omega⟩ := by
  classical
  -- f(e_i) for edge {i, i+1} (0 ≤ i ≤ n - 2), matching 1-indexed i' = i + 1:
  -- if n % 2 ≠ (i + 1) % 2 then (i + 2) / 2 else (n + i + 1) / 2
  let elbl (i : ℕ) : ℕ :=
    if n % 2 ≠ (i + 1) % 2 then (i + 2) / 2 else (n + i + 1) / 2
  let f : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun a b => elbl (min a.1 b.1), fun a b => by simp [min_comm]⟩
  have hf_adj : ∀ i : ℕ, (hi : i + 1 < n) →
      f s(⟨i, by omega⟩, ⟨i + 1, hi⟩) = elbl i := by
    intro i hi
    change elbl (min i (i + 1)) = elbl i
    rw [min_eq_left (Nat.le_succ i)]
  have hcard : (pathGraph n).edgeFinset.card = n - 1 := by
    rw [← Finset.card_fin (n - 1)]
    refine Finset.card_bij (t := (Finset.univ : Finset (Fin (n - 1))))
      (fun e he => ⟨Sym2.lift ⟨fun a b => min a.1 b.1, fun a b => min_comm _ _⟩ e, by
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have ha := a.2; have hb := b.2
          change a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 at he
          rcases he with h | h <;> change min a.1 b.1 < n - 1 <;> omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro e1 h1 e2 h2 hEq
      rw [SimpleGraph.mem_edgeFinset] at h1 h2
      have hv := congrArg Fin.val hEq
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        induction e2 using Sym2.ind with
        | _ a2 b2 =>
          change a1.1 + 1 = b1.1 ∨ b1.1 + 1 = a1.1 at h1
          change a2.1 + 1 = b2.1 ∨ b2.1 + 1 = a2.1 at h2
          change min a1.1 b1.1 = min a2.1 b2.1 at hv
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · rw [Fin.ext (show a1.1 = a2.1 by omega), Fin.ext (show b1.1 = b2.1 by omega)]
          · rw [Fin.ext (show a1.1 = b2.1 by omega), Fin.ext (show b1.1 = a2.1 by omega), Sym2.eq_swap]
          · rw [Fin.ext (show b1.1 = a2.1 by omega), Fin.ext (show a1.1 = b2.1 by omega), Sym2.eq_swap]
          · rw [Fin.ext (show b1.1 = b2.1 by omega), Fin.ext (show a1.1 = a2.1 by omega)]
    · intro i _
      refine ⟨s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]; left; rfl
      · apply Fin.ext; change min i.1 (i.1 + 1) = i.1; exact min_eq_left (Nat.le_succ _)
  -- Verify elbl is a bijection Fin (n-1) → Icc 1 (n-1)
  have helbl_range : ∀ i, i < n - 1 → 1 ≤ elbl i ∧ elbl i ≤ n - 1 := by
    intro i hi; unfold elbl; split <;> omega
  have helbl_inj : ∀ i j, i < n - 1 → j < n - 1 → elbl i = elbl j → i = j := by
    intro i j hi hj h
    unfold elbl at h
    split at h <;> split at h <;> omega
  have hbij : Set.BijOn f (pathGraph n).edgeSet (Set.Icc 1 (pathGraph n).edgeFinset.card) := by
    rw [hcard]
    refine ⟨?_, ?_, ?_⟩
    · intro e hab
      induction e using Sym2.ind with
      | _ a b =>
        have ha := a.2; have hb := b.2
        change a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 at hab
        have hm : min a.1 b.1 < n - 1 := by rcases hab with h | h <;> omega
        exact helbl_range _ hm
    · intro e1 h1 e2 h2 hEq
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        induction e2 using Sym2.ind with
        | _ a2 b2 =>
          have ha1 := a1.2; have hb1 := b1.2; have ha2 := a2.2; have hb2 := b2.2
          change a1.1 + 1 = b1.1 ∨ b1.1 + 1 = a1.1 at h1
          change a2.1 + 1 = b2.1 ∨ b2.1 + 1 = a2.1 at h2
          have hm1 : min a1.1 b1.1 < n - 1 := by rcases h1 with h | h <;> omega
          have hm2 : min a2.1 b2.1 < n - 1 := by rcases h2 with h | h <;> omega
          have hmin := helbl_inj _ _ hm1 hm2 hEq
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · rw [Fin.ext (show a1.1 = a2.1 by omega), Fin.ext (show b1.1 = b2.1 by omega)]
          · rw [Fin.ext (show a1.1 = b2.1 by omega), Fin.ext (show b1.1 = a2.1 by omega), Sym2.eq_swap]
          · rw [Fin.ext (show b1.1 = a2.1 by omega), Fin.ext (show a1.1 = b2.1 by omega), Sym2.eq_swap]
          · rw [Fin.ext (show b1.1 = b2.1 by omega), Fin.ext (show a1.1 = a2.1 by omega)]
    · intro y hy
      obtain ⟨hy1, hyn⟩ := hy
      by_cases hlow : y ≤ n / 2
      · by_cases hpar : n % 2 = 0
        · let i := 2 * y - 2
          have hi : i + 1 < n := by dsimp [i]; omega
          have heq : elbl i = y := by unfold elbl; dsimp [i]; split <;> omega
          exact ⟨s(⟨i, by omega⟩, ⟨i + 1, hi⟩), Or.inl rfl, (hf_adj i hi).trans heq⟩
        · let i := 2 * y - 1
          have hi : i + 1 < n := by dsimp [i]; omega
          have heq : elbl i = y := by unfold elbl; dsimp [i]; split <;> omega
          exact ⟨s(⟨i, by omega⟩, ⟨i + 1, hi⟩), Or.inl rfl, (hf_adj i hi).trans heq⟩
      · let i := 2 * y - n - 1
        have hi : i + 1 < n := by dsimp [i]; omega
        have heq : elbl i = y := by unfold elbl; dsimp [i]; split <;> omega
        exact ⟨s(⟨i, by omega⟩, ⟨i + 1, hi⟩), Or.inl rfl, (hf_adj i hi).trans heq⟩
  -- Compute degrees and vertex sums
  have hnbr0 : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
    change 0 + 1 = j.1 ∨ j.1 + 1 = 0 ↔ j.1 = 1; omega
  have hnbrlast : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
    have hj := j.2
    change (n - 1) + 1 = j.1 ∨ j.1 + 1 = n - 1 ↔ j.1 = n - 2; omega
  have hnbrmid : ∀ (j : Fin n) (hj0 : 0 < j.1) (hjn : j.1 < n - 1),
      (pathGraph n).neighborFinset j = {⟨j.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩} := by
    intro j hj0 hjn; ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    change j.1 + 1 = x.1 ∨ x.1 + 1 = j.1 ↔ x.1 = j.1 - 1 ∨ x.1 = j.1 + 1; omega
  have hdeg0 : (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr0, Finset.card_singleton]
  have hdeglast : (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbrlast, Finset.card_singleton]
  have hdegmid : ∀ j : Fin n, 0 < j.1 → j.1 < n - 1 → (pathGraph n).degree j = 2 := by
    intro j hj0 hjn
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbrmid j hj0 hjn,
      Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
  have hvsum0 : vsum (pathGraph n) f ⟨0, by omega⟩ = elbl 0 := by
    rw [vsum_eq_sum_neighborFinset, hnbr0, Finset.sum_singleton]; exact hf_adj 0 (by omega)
  have hvsumlast : vsum (pathGraph n) f ⟨n - 1, by omega⟩ = elbl (n - 2) := by
    rw [vsum_eq_sum_neighborFinset, hnbrlast, Finset.sum_singleton, Sym2.eq_swap]
    change elbl (min (n - 2) (n - 1)) = elbl (n - 2); congr 1; omega
  have hvsummid : ∀ j : Fin n, 0 < j.1 → j.1 < n - 1 →
      vsum (pathGraph n) f j = elbl (j.1 - 1) + elbl j.1 := by
    intro j hj0 hjn
    rw [vsum_eq_sum_neighborFinset, hnbrmid j hj0 hjn,
      Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    have h1 : f s(j, ⟨j.1 - 1, by omega⟩) = elbl (j.1 - 1) := by
      change elbl (min j.1 (j.1 - 1)) = elbl (j.1 - 1); congr 1; omega
    have h2 : f s(j, ⟨j.1 + 1, by omega⟩) = elbl j.1 := by
      change elbl (min j.1 (j.1 + 1)) = elbl j.1; congr 1; omega
    rw [h1, h2]
  -- Exact closed form for internal sums: elbl (j-1) + elbl j = n / 2 + j + 1
  have hmid_val : ∀ j : ℕ, 0 < j → j < n - 1 → elbl (j - 1) + elbl j = n / 2 + j + 1 := by
    intro j hj0 hjn
    unfold elbl
    split <;> split <;> omega
  have h0_le : elbl 0 ≤ n / 2 + 1 := by unfold elbl; split <;> omega
  have hlast_le : elbl (n - 2) ≤ n / 2 + 1 := by unfold elbl; split <;> omega
  have h0_ne_last : elbl 0 ≠ elbl (n - 2) := fun h => by
    have := helbl_inj 0 (n - 2) (by omega) (by omega) h; omega
  have hinj : Function.Injective (vsum (pathGraph n) f) := by
    intro a b hab
    have ha := a.2; have hb := b.2
    apply Fin.ext
    by_cases ha0 : a.1 = 0
    · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
      by_cases hb0 : b.1 = 0
      · omega
      · by_cases hbn : b.1 = n - 1
        · have hb' : b = ⟨n - 1, by omega⟩ := Fin.ext hbn
          rw [ha', hb', hvsum0, hvsumlast] at hab; exact (h0_ne_last hab).elim
        · rw [ha', hvsum0, hvsummid b (by omega) (by omega), hmid_val b.1 (by omega) (by omega)] at hab; omega
    · by_cases han : a.1 = n - 1
      · have ha' : a = ⟨n - 1, by omega⟩ := Fin.ext han
        by_cases hb0 : b.1 = 0
        · have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
          rw [ha', hb', hvsum0, hvsumlast] at hab; exact (h0_ne_last hab.symm).elim
        · by_cases hbn : b.1 = n - 1
          · omega
          · rw [ha', hvsumlast, hvsummid b (by omega) (by omega), hmid_val b.1 (by omega) (by omega)] at hab; omega
      · by_cases hb0 : b.1 = 0
        · have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
          rw [hb', hvsum0, hvsummid a (by omega) (by omega), hmid_val a.1 (by omega) (by omega)] at hab; omega
        · by_cases hbn : b.1 = n - 1
          · have hb' : b = ⟨n - 1, by omega⟩ := Fin.ext hbn
            rw [hb', hvsumlast, hvsummid a (by omega) (by omega), hmid_val a.1 (by omega) (by omega)] at hab; omega
          · rw [hvsummid a (by omega) (by omega), hvsummid b (by omega) (by omega),
              hmid_val a.1 (by omega) (by omega), hmid_val b.1 (by omega) (by omega)] at hab; omega
  have hstrong : ∀ a b : Fin n, (pathGraph n).degree a < (pathGraph n).degree b →
      vsum (pathGraph n) f a < vsum (pathGraph n) f b := by
    intro a b hlt
    have ha := a.2; have hb := b.2
    have ha_end : a.1 = 0 ∨ a.1 = n - 1 := by
      by_contra h
      have hda := hdegmid a (by omega) (by omega)
      by_cases hb0 : b.1 = 0
      · have : b = ⟨0, by omega⟩ := Fin.ext hb0; rw [this, hdeg0] at hlt; omega
      · by_cases hbn : b.1 = n - 1
        · have : b = ⟨n - 1, by omega⟩ := Fin.ext hbn; rw [this, hdeglast] at hlt; omega
        · have hdb := hdegmid b (by omega) (by omega); omega
    have hb_mid : 0 < b.1 ∧ b.1 < n - 1 := by
      constructor
      · by_contra h0; have : b = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this, hdeg0] at hlt
        rcases ha_end with h | h
        · have : a = ⟨0, by omega⟩ := Fin.ext h; rw [this, hdeg0] at hlt; omega
        · have : a = ⟨n - 1, by omega⟩ := Fin.ext h; rw [this, hdeglast] at hlt; omega
      · by_contra hbn; have : b = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this, hdeglast] at hlt
        rcases ha_end with h | h
        · have : a = ⟨0, by omega⟩ := Fin.ext h; rw [this, hdeg0] at hlt; omega
        · have : a = ⟨n - 1, by omega⟩ := Fin.ext h; rw [this, hdeglast] at hlt; omega
    rw [hvsummid b hb_mid.1 hb_mid.2, hmid_val b.1 hb_mid.1 hb_mid.2]
    rcases ha_end with h | h
    · have : a = ⟨0, by omega⟩ := Fin.ext h; rw [this, hvsum0]; omega
    · have : a = ⟨n - 1, by omega⟩ := Fin.ext h; rw [this, hvsumlast]; omega
  refine ⟨f, ⟨hbij, hinj, hstrong⟩, ?_⟩
  intro w hw
  have hw_lt := w.2
  rw [hvsummid ⟨n - 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
    hmid_val (n - 2) (by omega) (by omega)]
  by_cases hw0 : w.1 = 0
  · have : w = ⟨0, by omega⟩ := Fin.ext hw0; rw [this, hvsum0]; omega
  · by_cases hwn : w.1 = n - 1
    · have : w = ⟨n - 1, by omega⟩ := Fin.ext hwn; rw [this, hvsumlast]; omega
    · rw [hvsummid w (by omega) (by omega), hmid_val w.1 (by omega) (by omega)]
      have : w.1 ≠ n - 2 := fun h => hw (Fin.ext h)
      omega

lemma pathGraph_extend_both (n : ℕ) (hn : 3 ≤ n) (u : Fin n) (hu1 : 1 ≤ u.1) (hu2 : u.1 ≤ n - 2)
    (f : Sym2 (Fin n) → ℕ) (hf : IsStrongLabel (pathGraph n) f)
    (hmax : ∀ w : Fin n, w ≠ u → vsum (pathGraph n) f w < vsum (pathGraph n) f u) :
    ∃ f' : Sym2 (Fin (n + 2)) → ℕ, IsStrongLabel (pathGraph (n + 2)) f' ∧
      ∀ w : Fin (n + 2), w ≠ ⟨u.1 + 1, by omega⟩ →
        vsum (pathGraph (n + 2)) f' w < vsum (pathGraph (n + 2)) f' ⟨u.1 + 1, by omega⟩ := by
  classical
  let L : Finset (Fin n) := {⟨0, by omega⟩, ⟨n - 1, by omega⟩}
  have hdeg_eq : ∀ x : Fin n, (pathGraph n).degree x = if x.1 = 0 ∨ x.1 = n - 1 then 1 else 2 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases h0 : x.1 = 0
    · rw [ite_eq_left (Or.inl h0)]
      have hset : (pathGraph n).neighborFinset x = {⟨1, by omega⟩} := by
        ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
        change x.1 + 1 = j.1 ∨ j.1 + 1 = x.1 ↔ j.1 = 1; omega
      rw [hset, Finset.card_singleton]
    · by_cases hn1 : x.1 = n - 1
      · rw [ite_eq_left (Or.inr hn1)]
        have hset : (pathGraph n).neighborFinset x = {⟨n - 2, by omega⟩} := by
          ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
          have hj := j.2
          change x.1 + 1 = j.1 ∨ j.1 + 1 = x.1 ↔ j.1 = n - 2; omega
        rw [hset, Finset.card_singleton]
      · rw [ite_eq_right (by omega)]
        have hset : (pathGraph n).neighborFinset x = {⟨x.1 - 1, by omega⟩, ⟨x.1 + 1, by omega⟩} := by
          ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
          have hx := x.2
          change x.1 + 1 = j.1 ∨ j.1 + 1 = x.1 ↔ j.1 = x.1 - 1 ∨ j.1 = x.1 + 1; omega
        rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
  have hmin : ∀ w : Fin n, 1 ≤ (pathGraph n).degree w := fun w => by rw [hdeg_eq]; split <;> omega
  have hL_leaf : ∀ x ∈ L, (pathGraph n).degree x = 1 := by
    intro x hx; simp [L] at hx; rw [hdeg_eq]; rcases hx with rfl | rfl <;> simp
  have hL_upper : ∀ x ∈ L, ∀ y : Fin n, (pathGraph n).degree y = 1 → y ∉ L →
      vsum (pathGraph n) f y < vsum (pathGraph n) f x := by
    intro x _ y hy hyNot
    rw [hdeg_eq] at hy
    by_cases h : y.1 = 0 ∨ y.1 = n - 1
    · exfalso; apply hyNot; simp only [L, Finset.mem_insert, Finset.mem_singleton]
      rcases h with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    · rw [ite_eq_right h] at hy; omega
  obtain ⟨fH, hfH, hmaxH⟩ := attach_pendant_upper_leaves (pathGraph n) hmin f hf L hL_leaf hL_upper
  have hdu : 2 ≤ (pathGraph n).degree u := by rw [hdeg_eq, ite_eq_right (by omega)]
  -- Build isomorphism attachLeavesGraph (pathGraph n) L ≃g pathGraph (n + 2)
  have h0L : (⟨0, by omega⟩ : Fin n) ∈ L := Finset.mem_insert_self _ _
  have hnL : (⟨n - 1, by omega⟩ : Fin n) ∈ L := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let fwd : Fin n ⊕ ↥L → Fin (n + 2) := fun x => match x with
    | Sum.inl i => ⟨i.1 + 1, by omega⟩
    | Sum.inr ⟨j, _⟩ => if j.1 = 0 then ⟨0, by omega⟩ else ⟨n + 1, by omega⟩
  let bwd : Fin (n + 2) → Fin n ⊕ ↥L := fun i =>
    if hi0 : i.1 = 0 then Sum.inr ⟨⟨0, by omega⟩, h0L⟩
    else if hin : i.1 = n + 1 then Sum.inr ⟨⟨n - 1, by omega⟩, hnL⟩
    else Sum.inl ⟨i.1 - 1, by omega⟩
  have hleft : Function.LeftInverse bwd fwd := by
    rintro (i | ⟨j, hj⟩)
    · simp only [fwd, bwd, dite_eq_right (show i.1 + 1 ≠ 0 by omega),
        dite_eq_right (show i.1 + 1 ≠ n + 1 by omega), Nat.add_sub_cancel]
    · simp only [L, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp [fwd, bwd]
      · simp only [fwd, bwd, ite_eq_right (show n - 1 ≠ 0 by omega),
          dite_eq_right (show n + 1 ≠ 0 by omega), dite_eq_left rfl]
        rfl
  have hright : Function.RightInverse bwd fwd := by
    intro i
    apply Fin.ext
    by_cases hi0 : i.1 = 0
    · simp only [bwd, dite_eq_left hi0, fwd, ite_true]; exact hi0.symm
    · by_cases hin : i.1 = n + 1
      · simp only [bwd, dite_eq_right hi0, dite_eq_left hin, fwd,
          ite_eq_right (show n - 1 ≠ 0 by omega)]
        exact hin.symm
      · simp only [bwd, dite_eq_right hi0, dite_eq_right hin, fwd]
        omega
  let e : attachLeavesGraph (pathGraph n) L ≃g pathGraph (n + 2) :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩)
        · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph, pathGraph]; omega
        · simp only [L, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph, pathGraph, ite_true, Fin.ext_iff]; omega
          · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph, pathGraph, ite_eq_right (show n - 1 ≠ 0 by omega), Fin.ext_iff]; omega
        · simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph, pathGraph, ite_true, Fin.ext_iff]; omega
          · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph, pathGraph, ite_eq_right (show n - 1 ≠ 0 by omega), Fin.ext_iff]; omega
        · simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph, pathGraph, ite_true,
              ite_eq_right (show n - 1 ≠ 0 by omega), iff_false] <;> omega }
  refine ⟨fun x => fH (Sym2.map e.symm x), isStrongLabel_of_iso e hfH, ?_⟩
  intro w hw
  have hvsum_tr : ∀ x : Fin (n + 2),
      vsum (pathGraph (n + 2)) (fun y => fH (Sym2.map e.symm y)) x =
      vsum (attachLeavesGraph (pathGraph n) L) fH (e.symm x) := by
    intro x
    rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
    refine Finset.sum_bij (fun a _ => e.symm a) ?_ ?_ ?_ ?_
    · intro a ha; rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact e.symm.map_adj_iff.mpr ha
    · intro a1 _ a2 _ h; exact e.symm.injective h
    · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb
      exact ⟨e b, ((pathGraph (n + 2)).mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hb), by simp⟩
    · intro a _; rfl
  have he_u : e.symm ⟨u.1 + 1, by omega⟩ = Sum.inl u := by
    have : e (Sum.inl u) = ⟨u.1 + 1, by omega⟩ := rfl
    rw [← this, e.symm_apply_apply]
  rw [hvsum_tr w, hvsum_tr ⟨u.1 + 1, by omega⟩, he_u]
  exact hmaxH u hmax hdu (e.symm w) (fun h => hw (by
    have h' : e (e.symm w) = e (Sum.inl u) := congrArg e h
    rw [e.apply_symm_apply] at h'
    exact h'))

lemma pathGraph_strong_max (n : ℕ) (hn : 3 ≤ n) (u : Fin n) (hu1 : 1 ≤ u.1) (hu2 : u.1 ≤ n - 2) :
    ∃ f : Sym2 (Fin n) → ℕ, IsStrongLabel (pathGraph n) f ∧
      ∀ w : Fin n, w ≠ u → vsum (pathGraph n) f w < vsum (pathGraph n) f u := by
  classical
  -- First handle the right half: n - 1 ≤ 2 * u.1
  have hright : ∀ (r : ℕ) (n0 : ℕ) (hn0 : 3 ≤ n0) (u0 : Fin n0),
      u0.1 = n0 - 2 →
      ∃ f : Sym2 (Fin (n0 + 2 * r)) → ℕ, IsStrongLabel (pathGraph (n0 + 2 * r)) f ∧
        ∀ w : Fin (n0 + 2 * r), w ≠ ⟨u0.1 + r, by omega⟩ →
          vsum (pathGraph (n0 + 2 * r)) f w < vsum (pathGraph (n0 + 2 * r)) f ⟨u0.1 + r, by omega⟩ := by
    intro r
    induction r with
    | zero =>
      intro n0 hn0 u0 hu0
      obtain ⟨f, hf, hmax⟩ := pathGraph_base_strong n0 hn0
      refine ⟨f, hf, ?_⟩
      intro w hw
      have heq : (⟨u0.1 + 0, by omega⟩ : Fin n0) = ⟨n0 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hw ⊢
      exact hmax w hw
    | succ r' ih =>
      intro n0 hn0 u0 hu0
      obtain ⟨f, hf, hmax⟩ := ih n0 hn0 u0 hu0
      obtain ⟨f', hf', hmax'⟩ := pathGraph_extend_both (n0 + 2 * r') (by omega)
        ⟨u0.1 + r', by omega⟩ (by dsimp only; omega) (by dsimp only; omega) f hf hmax
      have heq_n : n0 + 2 * r' + 2 = n0 + 2 * (r' + 1) := by omega
      let e : pathGraph (n0 + 2 * r' + 2) ≃g pathGraph (n0 + 2 * (r' + 1)) :=
        { toFun := fun i => ⟨i.1, by omega⟩
          invFun := fun i => ⟨i.1, by omega⟩
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Fin.ext rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      refine ⟨fun x => f' (Sym2.map e.symm x), isStrongLabel_of_iso e hf', ?_⟩
      intro w hw
      have hvsum_tr : ∀ x : Fin (n0 + 2 * (r' + 1)),
          vsum (pathGraph (n0 + 2 * (r' + 1))) (fun y => f' (Sym2.map e.symm y)) x =
          vsum (pathGraph (n0 + 2 * r' + 2)) f' (e.symm x) := by
        intro x
        rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
        refine Finset.sum_bij (fun a _ => e.symm a) ?_ ?_ ?_ ?_
        · intro a ha; rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact e.symm.map_adj_iff.mpr ha
        · intro a1 _ a2 _ h; exact e.symm.injective h
        · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb
          exact ⟨e b, ((pathGraph _).mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hb), by simp⟩
        · intro a _; rfl
      rw [hvsum_tr, hvsum_tr]
      exact hmax' (e.symm w) (fun h => hw (by apply Fin.ext; have := congrArg Fin.val h; dsimp [e] at this; omega))
  by_cases hhalf : n - 1 ≤ 2 * u.1
  · let r := n - 2 - u.1
    let n0 := 2 * u.1 + 4 - n
    have hn0 : 3 ≤ n0 := by dsimp [n0]; omega
    have hsum_n : n0 + 2 * r = n := by dsimp [n0, r]; omega
    obtain ⟨f0, hf0, hmax0⟩ := hright r n0 hn0 ⟨n0 - 2, by omega⟩ rfl
    let e : pathGraph (n0 + 2 * r) ≃g pathGraph n :=
      { toFun := fun i => ⟨i.1, by omega⟩
        invFun := fun i => ⟨i.1, by omega⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    refine ⟨fun x => f0 (Sym2.map e.symm x), isStrongLabel_of_iso e hf0, ?_⟩
    intro w hw
    have hvsum_tr : ∀ x : Fin n,
        vsum (pathGraph n) (fun y => f0 (Sym2.map e.symm y)) x =
        vsum (pathGraph (n0 + 2 * r)) f0 (e.symm x) := by
      intro x
      rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
      refine Finset.sum_bij (fun a _ => e.symm a) ?_ ?_ ?_ ?_
      · intro a ha; rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact e.symm.map_adj_iff.mpr ha
      · intro a1 _ a2 _ h; exact e.symm.injective h
      · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb
        exact ⟨e b, ((pathGraph _).mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hb), by simp⟩
      · intro a _; rfl
    rw [hvsum_tr, hvsum_tr]
    have heu : e.symm u = ⟨n0 - 2 + r, by omega⟩ := Fin.ext (by change u.1 = n0 - 2 + r; dsimp [n0, r]; omega)
    rw [heu]
    exact hmax0 (e.symm w) (fun h => hw (by rw [← heu] at h; exact e.symm.injective h))
  · -- Reverse the path!
    let u' : Fin n := ⟨n - 1 - u.1, by omega⟩
    let r := n - 2 - u'.1
    let n0 := 2 * u'.1 + 4 - n
    have hn0 : 3 ≤ n0 := by dsimp [n0, u']; omega
    have hsum_n : n0 + 2 * r = n := by dsimp [n0, r, u']; omega
    obtain ⟨f0, hf0, hmax0⟩ := hright r n0 hn0 ⟨n0 - 2, by omega⟩ rfl
    let e : pathGraph (n0 + 2 * r) ≃g pathGraph n :=
      { toFun := fun i => ⟨n - 1 - i.1, by omega⟩
        invFun := fun i => ⟨n - 1 - i.1, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp only; omega)
        right_inv := fun i => Fin.ext (by dsimp only; omega)
        map_rel_iff' := by
          intro a b
          have ha := a.2; have hb := b.2
          simp only [Equiv.coe_fn_mk, pathGraph]; omega }
    refine ⟨fun x => f0 (Sym2.map e.symm x), isStrongLabel_of_iso e hf0, ?_⟩
    intro w hw
    have hvsum_tr : ∀ x : Fin n,
        vsum (pathGraph n) (fun y => f0 (Sym2.map e.symm y)) x =
        vsum (pathGraph (n0 + 2 * r)) f0 (e.symm x) := by
      intro x
      rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
      refine Finset.sum_bij (fun a _ => e.symm a) ?_ ?_ ?_ ?_
      · intro a ha; rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact e.symm.map_adj_iff.mpr ha
      · intro a1 _ a2 _ h; exact e.symm.injective h
      · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb
        exact ⟨e b, ((pathGraph _).mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hb), by simp⟩
      · intro a _; rfl
    rw [hvsum_tr, hvsum_tr]
    have heu : e.symm u = ⟨n0 - 2 + r, by omega⟩ := Fin.ext (by dsimp [e, n0, r, u']; omega)
    rw [heu]
    exact hmax0 (e.symm w) (fun h => hw (by rw [← heu] at h; exact e.symm.injective h))

lemma induce_erase_leaf_isTree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (L : Finset V) (hL_leaf : ∀ x ∈ L, G.degree x = 1)
    (hL_not_all : (Finset.univ \ L).Nonempty) :
    (G.induce {x : V | x ∉ L}).IsTree := by
  classical
  constructor
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    obtain ⟨r, hr⟩ := hL_not_all
    have hr' : r ∉ L := (Finset.mem_sdiff.mp hr).2
    refine ⟨⟨r, hr'⟩, fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨p, hp⟩ := (hT.1 r x).exists_isPath
    -- Every internal vertex of p has degree ≥ 2, so is not in L
    have hall : ∀ y ∈ p.support, y ∉ L := by
      intro y hy hyL
      by_cases hyr : y = r
      · exact hr' (hyr ▸ hyL)
      · by_cases hyx : y = x
        · exact hx (hyx ▸ hyL)
        · -- y is strictly interior to path p, so has 2 distinct neighbors in G -> deg ≥ 2
          have hdeg2 : 2 ≤ G.degree y := by
            let p1 := p.takeUntil y hy
            let p2 := p.dropUntil y hy
            have hp1_ne : p1.length ≥ 1 := by
              cases hp1 : p1 with
              | nil => exact (hyr rfl).elim
              | cons _ _ => simp
            have hp2_ne : p2.length ≥ 1 := by
              cases hp2 : p2 with
              | nil => exact (hyx rfl).elim
              | cons _ _ => simp
            -- Last vertex before y on p1, first vertex after y on p2
            have hp1r_ne : p1.reverse.length ≥ 1 := by simpa using hp1_ne
            cases h1 : p1.reverse with
            | nil => simp [h1] at hp1r_ne
            | @cons _ a _ hya q1 =>
              cases h2 : p2 with
              | nil => simp [h2] at hp2_ne
              | @cons _ b _ hyb q2 =>
                have hab : a ≠ b := by
                  intro hEq; subst hEq
                  have ha_p1 : a ∈ p1.support := by
                    have : a ∈ p1.reverse.support := by rw [h1]; simp
                    simpa using this
                  have ha_p2 : a ∈ p2.support := by rw [h2]; simp
                  have hsplit := SimpleGraph.Walk.take_spec p hy
                  have hnd := hp.support_nodup
                  rw [← hsplit, SimpleGraph.Walk.support_append] at hnd
                  -- a ∈ p1.support and a ∈ p2.support.tail -> contradicts nodup
                  have ha_tail : a ∈ p2.support.tail := by rw [h2]; simp
                  have hdisj := List.nodup_append.mp hnd |>.2.2
                  exact hdisj a ha_p1 a ha_tail rfl
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset y := by
                  intro z hz; simp at hz; rcases hz with rfl | rfl
                  · exact (G.mem_neighborFinset _ _).mpr hya
                  · exact (G.mem_neighborFinset _ _).mpr hyb
                exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
          have := hL_leaf y hyL; omega
    -- Lift p to G.induce
    have hlift : ∀ (a b : V) (ha : a ∉ L) (hb : b ∉ L) (q : G.Walk a b),
        (∀ y ∈ q.support, y ∉ L) → (G.induce {x : V | x ∉ L}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb q hq
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w huv q' ih =>
        have hv : v ∉ L := hq v (by simp)
        have hadj : (G.induce {x : V | x ∉ L}).Adj ⟨u, ha⟩ ⟨v, hv⟩ := huv
        exact hadj.reachable.trans (ih hv hb (fun y hy => hq y (by simp [hy])))
    exact hlift r x hr' hx p hall
  · intro ⟨v, hv⟩ c hc
    let emb : G.induce {x : V | x ∉ L} ↪g G := SimpleGraph.Embedding.induce {x : V | x ∉ L}
    exact hT.2 (c.map emb.toHom) (hc.map emb.injective)

lemma spider_strongly_antimagic :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTree → 3 ≤ n →
      (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card ≤ 1 →
      ∃ f : Sym2 V → ℕ, IsStrongLabel G f := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G _ hcard hT hn hsp
    by_cases h0 : (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card = 0
    · -- G is a path!
      have hdeg2 : ∀ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card ≤ 2 := by
        intro v _
        have hnot3 : ¬ 3 ≤ G.degree v := by
          intro h3
          have hpos : 0 < (Finset.univ.filter fun x : V => 3 ≤ G.degree x).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩⟩
          omega
        have heq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
          ext u; simp [SimpleGraph.mem_neighborFinset]
        rw [heq, SimpleGraph.card_neighborFinset_eq_degree]; omega
      have hsum : 2 * (Finset.univ : Finset V).card ≤
          (∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card) + 2 := by
        have heq : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = G.degree v := fun v => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
        simp_rw [heq]
        have hhs := G.sum_degrees_eq_twice_card_edges
        have hte := hT.card_edgeFinset
        rw [Finset.card_univ]
        omega
      obtain ⟨π, hπinj, _, hπsurj, hπadj⟩ :=
        path_enum_of_induced_tree hT.2 Finset.univ (Finset.card_pos.mp (by rw [Finset.card_univ]; omega)) hdeg2 hsum
      have hU : (Finset.univ : Finset V).card = n := by rw [Finset.card_univ]; exact hcard
      let eV : Fin n ≃ V := Equiv.ofBijective (fun i => π ⟨i.1, by omega⟩)
        ⟨fun i j h => Fin.ext (by have := congrArg Fin.val (hπinj h); dsimp only at this; exact this),
         fun v => let ⟨i, hi⟩ := hπsurj v (Finset.mem_univ v); ⟨⟨i.1, by omega⟩, hi⟩⟩
      let e : pathGraph n ≃g G :=
        { toEquiv := eV
          map_rel_iff' := by
            intro i j
            change G.Adj (π ⟨i.1, by omega⟩) (π ⟨j.1, by omega⟩) ↔ _
            rw [hπadj]; rfl }
      obtain ⟨f, hf, _⟩ := pathGraph_base_strong n hn
      exact ⟨fun x => f (Sym2.map e.symm x), isStrongLabel_of_iso e hf⟩
    · -- Unique center u of degree ≥ 3
      have h1 : (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card = 1 := by omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
      have hu_deg3 : 3 ≤ G.degree u := by
        have : u ∈ Finset.univ.filter fun v : V => 3 ≤ G.degree v := by rw [hu_eq]; simp
        exact (Finset.mem_filter.mp this).2
      have h_other_deg2 : ∀ v : V, v ≠ u → G.degree v ≤ 2 := by
        intro v hv
        by_contra h3
        have hmem : v ∈ Finset.univ.filter fun x : V => 3 ≤ G.degree x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
        rw [hu_eq, Finset.mem_singleton] at hmem
        exact hv hmem
      have hmin : ∀ v : V, 1 ≤ G.degree v := by
        intro v
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨w, hvw⟩ := exists_ne v
        obtain ⟨p⟩ := hT.1 v w
        cases p with
        | nil => exact (hvw rfl).elim
        | cons h _ =>
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr h⟩
      by_cases hleaf_u : ∃ w : V, G.Adj u w ∧ G.degree w = 1
      · -- Case 1: u has a leaf neighbor w -> delete w!
        obtain ⟨w, huw, hw1⟩ := hleaf_u
        let L : Finset V := {w}
        let V' := {x : V // x ∉ L}
        let G' := G.induce {x : V | x ∉ L}
        have huV' : u ∉ L := by simp [L, huw.ne]
        have hT' : G'.IsTree := induce_erase_leaf_isTree hT L
          (by intro x hx; simp [L] at hx; rwa [hx]) ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huV'⟩⟩
        have hcard' : Fintype.card V' = n - 1 := by
          have : Fintype.card V' = (Finset.univ.filter fun x : V => x ∉ L).card := Fintype.card_subtype _
          rw [this]
          have hf : Finset.univ.filter (fun x : V => x ∉ L) = Finset.univ.erase w := by
            ext x; simp [L]
          rw [hf, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]
        have hn4 : 4 ≤ n := by
          have : G.degree u + 1 ≤ n := by
            rw [← hcard, ← Finset.card_univ, ← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : insert u (G.neighborFinset u) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp)] at hle
            exact hle
          omega
        -- Degrees in G'
        have hdeg'_u : G'.degree ⟨u, huV'⟩ = G.degree u - 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hbij : (G'.neighborFinset ⟨u, huV'⟩).card = ((G.neighborFinset u).erase w).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              have hax : G.Adj u x.1 := (G'.mem_neighborFinset _ _).mp hx
              have hxw : x.1 ≠ w := by intro h; exact x.2 (by simp [L, h])
              exact Finset.mem_erase.mpr ⟨hxw, (G.mem_neighborFinset _ _).mpr hax⟩
            · intro x _ y _ h; exact Subtype.ext h
            · intro y hy
              obtain ⟨hyw, hyu⟩ := Finset.mem_erase.mp hy
              exact ⟨⟨y, by simp [L, hyw]⟩, (G'.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hyu), rfl⟩
          rw [hbij, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huw)]
        have hdeg'_ne : ∀ x : V', x.1 ≠ u → G'.degree x = G.degree x.1 := by
          intro x hxu
          have hnotw : ¬ G.Adj x.1 w := by
            intro hxw
            have hnbr : (G.neighborFinset w).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hw1]
            have hEq := Finset.card_le_one.mp (le_of_eq hnbr) x.1 ((G.mem_neighborFinset _ _).mpr hxw.symm)
              u ((G.mem_neighborFinset _ _).mpr huw.symm)
            exact hxu hEq
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy; exact (G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp hy)
          · intro y1 _ y2 _ h; exact Subtype.ext h
          · intro y hy
            have hxy : G.Adj x.1 y := (G.mem_neighborFinset _ _).mp hy
            have hyw : y ≠ w := fun h => hnotw (h ▸ hxy)
            exact ⟨⟨y, by simp [L, hyw]⟩, (G'.mem_neighborFinset _ _).mpr hxy, rfl⟩
        -- Get strongly antimagic labeling f' of G' where ⟨u, huV'⟩ is strictly max-sum
        have hf'_ex : ∃ f' : Sym2 V' → ℕ, IsStrongLabel G' f' ∧
            ∀ x : V', G'.degree x ≤ G'.degree ⟨u, huV'⟩ → x = ⟨u, huV'⟩ ∨ vsum G' f' x < vsum G' f' ⟨u, huV'⟩ := by
          by_cases hdu3 : G.degree u = 3
          · -- G' is a path!
            have hdeg2' : ∀ x ∈ (Finset.univ : Finset V'), (Finset.univ.filter (G'.Adj x)).card ≤ 2 := by
              intro x _
              have heq : Finset.univ.filter (G'.Adj x) = G'.neighborFinset x := by
                ext y; simp [SimpleGraph.mem_neighborFinset]
              rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
              by_cases hx : x.1 = u
              · have : x = ⟨u, huV'⟩ := Subtype.ext hx; rw [this, hdeg'_u, hdu3]
              · rw [hdeg'_ne x hx]; exact h_other_deg2 x.1 hx
            have hsum' : 2 * (Finset.univ : Finset V').card ≤
                (∑ x ∈ (Finset.univ : Finset V'), (Finset.univ.filter (G'.Adj x)).card) + 2 := by
              have heq : ∀ x : V', (Finset.univ.filter (G'.Adj x)).card = G'.degree x := fun x => by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
              simp_rw [heq]
              have hhs : ∑ x : V', G'.degree x = 2 * G'.edgeFinset.card := G'.sum_degrees_eq_twice_card_edges
              have hte : G'.edgeFinset.card + 1 = Fintype.card V' := hT'.card_edgeFinset
              rw [Finset.card_univ]
              omega
            have hU' : (Finset.univ : Finset V').card = n - 1 := by rw [Finset.card_univ]; exact hcard'
            obtain ⟨π, hπinj, _, hπsurj, hπadj⟩ :=
              path_enum_of_induced_tree hT'.2 Finset.univ (Finset.card_pos.mp (by omega)) hdeg2' hsum'
            let eV : Fin (n - 1) ≃ V' := Equiv.ofBijective (fun i => π ⟨i.1, by omega⟩)
              ⟨fun i j h => Fin.ext (by have := congrArg Fin.val (hπinj h); dsimp only at this; exact this),
               fun x => let ⟨i, hi⟩ := hπsurj x (Finset.mem_univ x); ⟨⟨i.1, by omega⟩, hi⟩⟩
            let e : pathGraph (n - 1) ≃g G' :=
              { toEquiv := eV
                map_rel_iff' := by intro i j; change G'.Adj (π ⟨i.1, by omega⟩) (π ⟨j.1, by omega⟩) ↔ _; rw [hπadj]; rfl }
            let iu := e.symm ⟨u, huV'⟩
            have hiu_deg : (pathGraph (n - 1)).degree iu = 2 := by
              have hd : G'.degree ⟨u, huV'⟩ = 2 := by rw [hdeg'_u, hdu3]
              rw [← hd, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
              · intro a ha; rw [SimpleGraph.mem_neighborFinset] at ha ⊢
                have := e.map_adj_iff.mpr ha; simpa [iu] using this
              · intro a1 _ a2 _ h; exact e.injective h
              · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb
                refine ⟨e.symm b, ((pathGraph _).mem_neighborFinset _ _).mpr ?_, by simp⟩
                simpa [iu] using e.symm.map_adj_iff.mpr hb
            have hiu1 : 1 ≤ iu.1 := by
              by_contra h0'; have hiu0 : iu = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hiu0, ← SimpleGraph.card_neighborFinset_eq_degree] at hiu_deg
              have hset : (pathGraph (n - 1)).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
                ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
                change 0 + 1 = j.1 ∨ j.1 + 1 = 0 ↔ j.1 = 1; omega
              rw [hset, Finset.card_singleton] at hiu_deg; omega
            have hiu2 : iu.1 ≤ n - 1 - 2 := by
              by_contra hhi; have := iu.2
              have hiul : iu = ⟨n - 1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hiul, ← SimpleGraph.card_neighborFinset_eq_degree] at hiu_deg
              have hset : (pathGraph (n - 1)).neighborFinset ⟨n - 1 - 1, by omega⟩ = {⟨n - 1 - 2, by omega⟩} := by
                ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
                have hj := j.2
                change (n - 1 - 1) + 1 = j.1 ∨ j.1 + 1 = n - 1 - 1 ↔ j.1 = n - 1 - 2; omega
              rw [hset, Finset.card_singleton] at hiu_deg; omega
            obtain ⟨f0, hf0, hmax0⟩ := pathGraph_strong_max (n - 1) (by omega) iu hiu1 hiu2
            refine ⟨fun x => f0 (Sym2.map e.symm x), isStrongLabel_of_iso e hf0, ?_⟩
            intro x _
            by_cases hx : x = ⟨u, huV'⟩
            · exact Or.inl hx
            · right
              have hvsum_tr : ∀ y : V',
                  vsum G' (fun z => f0 (Sym2.map e.symm z)) y = vsum (pathGraph (n - 1)) f0 (e.symm y) := by
                intro y
                rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
                refine Finset.sum_bij (fun a _ => e.symm a) ?_ ?_ ?_ ?_
                · intro a ha; rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact e.symm.map_adj_iff.mpr ha
                · intro a1 _ a2 _ h; exact e.symm.injective h
                · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb
                  exact ⟨e b, (G'.mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hb), by simp⟩
                · intro a _; rfl
              change vsum G' (fun z => f0 (Sym2.map e.symm z)) x < vsum G' (fun z => f0 (Sym2.map e.symm z)) ⟨u, huV'⟩
              rw [hvsum_tr x, hvsum_tr ⟨u, huV'⟩]
              exact hmax0 (e.symm x) (fun h => hx (e.symm.injective h))
          · -- G' is still a spider with unique center ⟨u, huV'⟩ of degree ≥ 3!
            have hdu4 : 4 ≤ G.degree u := by omega
            have hsp' : (Finset.univ.filter fun x : V' => 3 ≤ G'.degree x).card ≤ 1 := by
              have hsub : (Finset.univ.filter fun x : V' => 3 ≤ G'.degree x) ⊆ {⟨u, huV'⟩} := by
                intro x hx
                have h3 := (Finset.mem_filter.mp hx).2
                rw [Finset.mem_singleton]
                apply Subtype.ext
                by_contra hxu
                rw [hdeg'_ne x hxu] at h3
                have := h_other_deg2 x.1 hxu; omega
              exact (Finset.card_le_card hsub).trans (by simp)
            obtain ⟨f', hf'⟩ := ih (n - 1) (by omega) V' G' hcard' hT' (by omega) hsp'
            refine ⟨f', hf', ?_⟩
            intro x _
            by_cases hx : x = ⟨u, huV'⟩
            · exact Or.inl hx
            · right
              have hxu : x.1 ≠ u := fun h => hx (Subtype.ext h)
              apply hf'.2.2
              rw [hdeg'_ne x hxu, hdeg'_u]
              have := h_other_deg2 x.1 hxu; omega
        obtain ⟨f', hf', hmax_u⟩ := hf'_ex
        have hmin' : ∀ x : V', 1 ≤ G'.degree x := by
          intro x
          by_cases hx : x.1 = u
          · have : x = ⟨u, huV'⟩ := Subtype.ext hx; rw [this, hdeg'_u]; omega
          · rw [hdeg'_ne x hx]; exact hmin x.1
        obtain ⟨f'', hf'', _, _, _, _, _, _⟩ := attach_pendant_max G' hmin' f' hf' ⟨u, huV'⟩ hmax_u
        -- Isomorphism addLeafGraph G' ⟨u, huV'⟩ ≃g G
        let e : addLeafGraph G' ⟨u, huV'⟩ ≃g G :=
          { toFun := fun x => match x with
              | none => w
              | some a => a.1
            invFun := fun x => if hx : x = w then none else some ⟨x, by simp [L, hx]⟩
            left_inv := by
              rintro (_ | ⟨a, ha⟩)
              · simp
              · have haw : a ≠ w := by intro h; exact ha (by simp [L, h])
                simp [haw]
            right_inv := by
              intro x; by_cases hx : x = w <;> simp [hx]
            map_rel_iff' := by
              rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩)
              · simp [Equiv.coe_fn_mk, addLeafGraph]
              · simp only [Equiv.coe_fn_mk, addLeafGraph]
                constructor
                · intro h
                  have hnbr : (G.neighborFinset w).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hw1]
                  have hEq := Finset.card_le_one.mp (le_of_eq hnbr) b ((G.mem_neighborFinset _ _).mpr h)
                    u ((G.mem_neighborFinset _ _).mpr huw.symm)
                  exact Subtype.ext hEq
                · intro h; have : b = u := congrArg Subtype.val h; rw [this]; exact huw.symm
              · simp only [Equiv.coe_fn_mk, addLeafGraph]
                constructor
                · intro h
                  have hnbr : (G.neighborFinset w).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hw1]
                  have hEq := Finset.card_le_one.mp (le_of_eq hnbr) a ((G.mem_neighborFinset _ _).mpr h.symm)
                    u ((G.mem_neighborFinset _ _).mpr huw.symm)
                  exact Subtype.ext hEq
                · intro h; have : a = u := congrArg Subtype.val h; rw [this]; exact huw
              · simp [Equiv.coe_fn_mk, addLeafGraph, G'] }
        exact ⟨fun x => f'' (Sym2.map e.symm x), isStrongLabel_of_iso e hf''⟩
      · -- Case 2: u has NO leaf neighbor -> strip all leaves!
        push Not at hleaf_u
        let L : Finset V := Finset.univ.filter fun x : V => G.degree x = 1
        have hu_notL : u ∉ L := by simp [L]; omega
        have hL_nonempty : L.Nonempty := by
          have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨w, hw⟩ := hT.exists_vert_degree_one_of_nontrivial
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
        let V' := {x : V // x ∉ L}
        let G' := G.induce {x : V | x ∉ L}
        have hT' : G'.IsTree := induce_erase_leaf_isTree hT L
          (fun x hx => (Finset.mem_filter.mp hx).2) ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notL⟩⟩
        have hcard'_lt : Fintype.card V' < n := by
          rw [Fintype.card_subtype]
          have hsub : Finset.univ.filter (fun x : V => x ∉ L) ⊂ Finset.univ := by
            obtain ⟨w, hw⟩ := hL_nonempty
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
            have : w ∈ Finset.univ.filter (fun x : V => x ∉ L) := by rw [h]; exact Finset.mem_univ w
            exact (Finset.mem_filter.mp this).2 hw
          calc (Finset.univ.filter (fun x : V => x ∉ L)).card < (Finset.univ : Finset V).card := Finset.card_lt_card hsub
            _ = n := by rw [Finset.card_univ]; exact hcard
        -- Every neighbor of u is in V', so deg_{G'} u = deg_G u ≥ 3 and |V'| ≥ 4
        have hdeg'_u : G'.degree ⟨u, hu_notL⟩ = G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; exact (G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp hx)
          · intro x _ y _ h; exact Subtype.ext h
          · intro y hy
            have huy : G.Adj u y := (G.mem_neighborFinset _ _).mp hy
            have hy_notL : y ∉ L := by simp [L]; exact hleaf_u y huy
            exact ⟨⟨y, hy_notL⟩, (G'.mem_neighborFinset _ _).mpr huy, rfl⟩
        have hcard'_ge3 : 3 ≤ Fintype.card V' := by
          have : G'.degree ⟨u, hu_notL⟩ + 1 ≤ Fintype.card V' := by
            rw [← Finset.card_univ, ← SimpleGraph.card_neighborFinset_eq_degree]
            have hle := Finset.card_le_card (Finset.subset_univ (insert ⟨u, hu_notL⟩ (G'.neighborFinset ⟨u, hu_notL⟩)))
            rw [Finset.card_insert_of_notMem (by simp)] at hle; exact hle
          omega
        have hdeg'_le : ∀ x : V', G'.degree x ≤ G.degree x.1 := by
          intro x
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : (G'.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
            intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
            exact (G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp ha)
          calc (G'.neighborFinset x).card = ((G'.neighborFinset x).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (G.neighborFinset x.1).card := Finset.card_le_card hsub
        have hsp' : (Finset.univ.filter fun x : V' => 3 ≤ G'.degree x).card ≤ 1 := by
          have hsub : (Finset.univ.filter fun x : V' => 3 ≤ G'.degree x) ⊆ {⟨u, hu_notL⟩} := by
            intro x hx
            have h3 := (Finset.mem_filter.mp hx).2
            rw [Finset.mem_singleton]; apply Subtype.ext
            by_contra hxu
            have := hdeg'_le x; have := h_other_deg2 x.1 hxu; omega
          exact (Finset.card_le_card hsub).trans (by simp)
        obtain ⟨f', hf'⟩ := ih (Fintype.card V') hcard'_lt V' G' rfl hT' hcard'_ge3 hsp'
        have hmin' : ∀ x : V', 1 ≤ G'.degree x := by
          intro x
          have hnt : Nontrivial V' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨y, hxy⟩ := exists_ne x
          obtain ⟨p⟩ := hT'.1 x y
          cases p with
          | nil => exact (hxy rfl).elim
          | cons h _ =>
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨_, (G'.mem_neighborFinset _ _).mpr h⟩
        let L' : Finset V' := Finset.univ.filter fun x : V' => G'.degree x = 1
        obtain ⟨fH, hfH, _⟩ := attach_pendant_upper_leaves G' hmin' f' hf' L'
          (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun _ _ y hy hyNot => (hyNot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)).elim)
        -- Bijection between L and L': every leaf w ∈ L has unique neighbor p(w) ∈ L', and every x ∈ L' has unique leaf neighbor in L!
        have hpar : ∀ w ∈ L, ∃! x : V', G.Adj w x.1 := by
          intro w hwL
          have hw1 : G.degree w = 1 := (Finset.mem_filter.mp hwL).2
          have hcard1 : (G.neighborFinset w).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hw1]
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1
          have hwy : G.Adj w y := (G.mem_neighborFinset _ _).mp (by rw [hy_eq]; simp)
          have hy_notL : y ∉ L := by
            intro hyL
            have hy1 : G.degree y = 1 := (Finset.mem_filter.mp hyL).2
            -- If both w and y have degree 1 and are adjacent, then G has only 2 vertices, contradicting n ≥ 3
            have hsub : (Finset.univ : Finset V) ⊆ {w, y} := by
              intro z _
              obtain ⟨p', hp'⟩ := (hT.1 w z).exists_isPath
              cases p' with
              | nil => simp
              | @cons _ b' _ hwb' q'' =>
                have hb'y : b' = y := by
                  have : b' ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr hwb'
                  rw [hy_eq, Finset.mem_singleton] at this; exact this
                subst b'
                cases q'' with
                | nil => simp
                | @cons _ c' _ hyc' _ =>
                  have hc'w : c' = w := by
                    have hnbr : (G.neighborFinset y).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hy1]
                    exact Finset.card_le_one.mp (le_of_eq hnbr) c' ((G.mem_neighborFinset _ _).mpr hyc')
                      w ((G.mem_neighborFinset _ _).mpr hwy.symm)
                  subst c'
                  have hnd := hp'.support_nodup
                  simp at hnd
            have hle := Finset.card_le_card hsub
            rw [Finset.card_univ, hcard, Finset.card_pair hwy.ne] at hle; omega
          refine ⟨⟨y, hy_notL⟩, hwy, ?_⟩
          rintro ⟨z, _⟩ hwz
          apply Subtype.ext
          have : z ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr hwz
          rw [hy_eq, Finset.mem_singleton] at this; exact this
        have hpar_in_L' : ∀ w (hw : w ∈ L), Classical.choose (hpar w hw) ∈ L' := by
          intro w hw
          let x := Classical.choose (hpar w hw)
          have hwx : G.Adj w x.1 := (Classical.choose_spec (hpar w hw)).1
          have hxu : x.1 ≠ u := fun h => hleaf_u w (h ▸ hwx.symm) ((Finset.mem_filter.mp hw).2)
          have hx2 : G.degree x.1 ≤ 2 := h_other_deg2 x.1 hxu
          have hx_ge1 : 1 ≤ G'.degree x := hmin' x
          have hx_lt : G'.degree x < G.degree x.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : (G'.neighborFinset x).image Subtype.val ⊂ G.neighborFinset x.1 := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
              · intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
                exact (G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp ha)
              · intro hEq
                have hw_in : w ∈ (G'.neighborFinset x).image Subtype.val := by
                  rw [hEq]; exact (G.mem_neighborFinset _ _).mpr hwx.symm
                obtain ⟨a, _, haw⟩ := Finset.mem_image.mp hw_in
                exact a.2 (haw.symm ▸ hw)
            calc (G'.neighborFinset x).card = ((G'.neighborFinset x).image Subtype.val).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
              _ < (G.neighborFinset x.1).card := Finset.card_lt_card hsub
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by change G'.degree x = 1; omega⟩
        have hchild : ∀ x ∈ L', ∃! w : V, w ∈ L ∧ G.Adj x.1 w := by
          intro x hxL'
          have hx1 : G'.degree x = 1 := (Finset.mem_filter.mp hxL').2
          have hxu : x.1 ≠ u := by intro h; have : x = ⟨u, hu_notL⟩ := Subtype.ext h; rw [this, hdeg'_u] at hx1; omega
          have hx_deg2 : G.degree x.1 = 2 := by
            have h1 := h_other_deg2 x.1 hxu
            have h2 : G.degree x.1 ≠ 1 := fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have h3 := hmin x.1; omega
          -- x has 2 neighbors in G, 1 in V', so exactly 1 in L!
          have hcard_L : ((G.neighborFinset x.1).filter fun w => w ∈ L).card = 1 := by
            have hpart : ((G.neighborFinset x.1).filter fun w => w ∈ L).card +
                ((G.neighborFinset x.1).filter fun w => w ∉ L).card = (G.neighborFinset x.1).card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
              congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter]; tauto
            have hnotL : ((G.neighborFinset x.1).filter fun w => w ∉ L).card = G'.degree x := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_
              · intro y hy; exact (G'.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hy).1)
              · intro y1 _ y2 _ h; exact congrArg Subtype.val h
              · intro a ha; exact ⟨a.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp ha), a.2⟩, Subtype.ext rfl⟩
            rw [hnotL, hx1, SimpleGraph.card_neighborFinset_eq_degree, hx_deg2] at hpart
            omega
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_L
          have hw_mem : w ∈ (G.neighborFinset x.1).filter fun z => z ∈ L := by rw [hw_eq]; simp
          obtain ⟨hw_adj, hwL⟩ := Finset.mem_filter.mp hw_mem
          refine ⟨w, ⟨hwL, (G.mem_neighborFinset _ _).mp hw_adj⟩, ?_⟩
          rintro z ⟨hzL, hxz⟩
          have : z ∈ (G.neighborFinset x.1).filter fun y => y ∈ L :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxz, hzL⟩
          rw [hw_eq, Finset.mem_singleton] at this; exact this
        -- Isomorphism attachLeavesGraph G' L' ≃g G
        let fwd : V' ⊕ ↥L' → V := fun z => match z with
          | Sum.inl x => x.1
          | Sum.inr ⟨x, hx⟩ => Classical.choose (hchild x hx)
        let bwd : V → V' ⊕ ↥L' := fun z =>
          if hz : z ∈ L then Sum.inr ⟨Classical.choose (hpar z hz), hpar_in_L' z hz⟩
          else Sum.inl ⟨z, hz⟩
        have hleft : Function.LeftInverse bwd fwd := by
          rintro (x | ⟨x, hx⟩)
          · simp [fwd, bwd, x.2]
          · simp only [fwd, bwd]
            have hspec := (Classical.choose_spec (hchild x hx)).1
            rw [dite_eq_left hspec.1]
            congr 1; apply Subtype.ext
            exact ((Classical.choose_spec (hpar _ hspec.1)).2 x hspec.2.symm).symm
        have hright : Function.RightInverse bwd fwd := by
          intro z
          by_cases hz : z ∈ L
          · simp only [bwd, dite_eq_left hz, fwd]
            have hspec := (Classical.choose_spec (hpar z hz)).1
            exact ((Classical.choose_spec (hchild _ (hpar_in_L' z hz))).2 z ⟨hz, hspec.symm⟩).symm
          · simp [bwd, hz, fwd]
        let e : attachLeavesGraph G' L' ≃g G :=
          { toFun := fwd
            invFun := bwd
            left_inv := hleft
            right_inv := hright
            map_rel_iff' := by
              rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩)
              · rfl
              · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph]
                have hspec := (Classical.choose_spec (hchild b hb)).1
                constructor
                · intro h
                  have := (Classical.choose_spec (hpar _ hspec.1)).2 a h.symm
                  have := this.trans ((Classical.choose_spec (hpar _ hspec.1)).2 b hspec.2.symm).symm
                  exact this
                · intro h; subst h; exact hspec.2
              · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph]
                have hspec := (Classical.choose_spec (hchild a ha)).1
                constructor
                · intro h
                  have := (Classical.choose_spec (hpar _ hspec.1)).2 b h
                  have := ((Classical.choose_spec (hpar _ hspec.1)).2 a hspec.2.symm).trans this.symm
                  exact this
                · intro h; subst h; exact hspec.2.symm
              · simp only [Equiv.coe_fn_mk, fwd, attachLeavesGraph, iff_false]
                intro hadj
                have hsa := (Classical.choose_spec (hchild a ha)).1
                have hsb := (Classical.choose_spec (hchild b hb)).1
                -- Two leaves in L cannot be adjacent (same argument as above, since n ≥ 3)
                have ha1 : G.degree (Classical.choose (hchild a ha)) = 1 := (Finset.mem_filter.mp hsa.1).2
                have hnbr : (G.neighborFinset (Classical.choose (hchild a ha))).card = 1 := by
                  rw [SimpleGraph.card_neighborFinset_eq_degree, ha1]
                have hEq := Finset.card_le_one.mp (le_of_eq hnbr)
                  (Classical.choose (hchild b hb)) ((G.mem_neighborFinset _ _).mpr hadj)
                  a.1 ((G.mem_neighborFinset _ _).mpr hsa.2.symm)
                exact a.2 (hEq ▸ hsb.1) }
        exact ⟨fun x => fH (Sym2.map e.symm x), isStrongLabel_of_iso e hfH⟩

end
end AntimagicCSE
