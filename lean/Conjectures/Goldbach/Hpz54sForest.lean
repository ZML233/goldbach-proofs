import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Defs

private lemma single_path_bound1 (k : ℕ) (S : Finset ℕ)
    [DecidablePred (fun j => j ∉ S ∧ j + 1 ∉ S)] :
    k - 1 ≤ ((Finset.range (k - 1)).filter (fun j => j ∉ S ∧ j + 1 ∉ S)).card + 2 * S.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (k - 1))
    (p := fun j => j ∉ S ∧ j + 1 ∉ S)
  rw [Finset.card_range] at hpart
  have hsub : (Finset.range (k - 1)).filter (fun j => ¬(j ∉ S ∧ j + 1 ∉ S)) ⊆
      S ∪ S.image (fun x => x - 1) := by
    intro j hj
    have hnot : ¬(j ∉ S ∧ j + 1 ∉ S) := (Finset.mem_filter.mp hj).2
    by_cases h1 : j ∈ S
    · exact Finset.mem_union_left _ h1
    · have h2 : j + 1 ∈ S := by
        by_contra h2
        exact hnot ⟨h1, h2⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, h2, by omega⟩)
  have hcard : ((Finset.range (k - 1)).filter (fun j => ¬(j ∉ S ∧ j + 1 ∉ S))).card ≤
      2 * S.card := by
    calc
      ((Finset.range (k - 1)).filter (fun j => ¬(j ∉ S ∧ j + 1 ∉ S))).card
          ≤ (S ∪ S.image (fun x => x - 1)).card := Finset.card_le_card hsub
      _ ≤ S.card + (S.image (fun x => x - 1)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * S.card := by omega
  omega

private lemma deleted_edges_le_half_add_card (S : Finset ℕ) :
    ∀ m : ℕ, ((Finset.range m).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card ≤
      m / 2 + (S ∩ Finset.range (m + 1)).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      simp
    | 1 =>
      by_cases h0 : 0 ∈ S ∨ 1 ∈ S
      · have hcard1 : ((Finset.range 1).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card ≤ 1 := by
          calc
            ((Finset.range 1).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card
                ≤ (Finset.range 1).card := Finset.card_filter_le _ _
            _ = 1 := Finset.card_range 1
        have hpos : 1 ≤ (S ∩ Finset.range (1 + 1)).card := by
          rcases h0 with h0 | h1
          · exact Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨h0, Finset.mem_range.mpr (by omega)⟩⟩
          · exact Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨h1, Finset.mem_range.mpr (by omega)⟩⟩
        omega
      · have hemp : (Finset.range 1).filter (fun j => j ∈ S ∨ j + 1 ∈ S) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro ⟨hj, hmem⟩
          have hj0 : j = 0 := by omega
          subst hj0
          exact h0 hmem
        rw [hemp, Finset.card_empty]
        omega
    | r + 2 =>
      have ihr := ih r (by omega)
      have hrange : Finset.range (r + 2) = Finset.range r ∪ ({r, r + 1} : Finset ℕ) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hfilt : (Finset.range (r + 2)).filter (fun j => j ∈ S ∨ j + 1 ∈ S) =
          (Finset.range r).filter (fun j => j ∈ S ∨ j + 1 ∈ S) ∪
            ({r, r + 1} : Finset ℕ).filter (fun j => j ∈ S ∨ j + 1 ∈ S) := by
        rw [hrange, Finset.filter_union]
      have hle_union :
          ((Finset.range (r + 2)).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card ≤
            ((Finset.range r).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card +
              (({r, r + 1} : Finset ℕ).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card := by
        rw [hfilt]
        exact Finset.card_union_le _ _
      by_cases hnew : r + 1 ∈ S ∨ r + 2 ∈ S
      · have hpair_le : (({r, r + 1} : Finset ℕ).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card ≤ 2 := by
          calc
            (({r, r + 1} : Finset ℕ).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card
                ≤ ({r, r + 1} : Finset ℕ).card := Finset.card_filter_le _ _
            _ ≤ 2 := Finset.card_le_two
        have hdisj : Disjoint (S ∩ Finset.range (r + 1)) (S ∩ ({r + 1, r + 2} : Finset ℕ)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 : x < r + 1 := Finset.mem_range.mp (Finset.mem_inter.mp hx1).2
          have h2 : x ∈ ({r + 1, r + 2} : Finset ℕ) := (Finset.mem_inter.mp hx2).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          omega
        have hsub_inter :
            (S ∩ Finset.range (r + 1)) ∪ (S ∩ ({r + 1, r + 2} : Finset ℕ)) ⊆
              S ∩ Finset.range (r + 2 + 1) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1,
              Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_inter.mp hx1).2; omega)⟩
          · have h2 : x ∈ ({r + 1, r + 2} : Finset ℕ) := (Finset.mem_inter.mp hx2).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx2).1,
              Finset.mem_range.mpr (by omega)⟩
        have hpos_new : 1 ≤ (S ∩ ({r + 1, r + 2} : Finset ℕ)).card := by
          rcases hnew with h1 | h2
          · exact Finset.card_pos.mpr ⟨r + 1, Finset.mem_inter.mpr ⟨h1, by simp⟩⟩
          · exact Finset.card_pos.mpr ⟨r + 2, Finset.mem_inter.mpr ⟨h2, by simp⟩⟩
        have hinc : (S ∩ Finset.range (r + 1)).card + 1 ≤ (S ∩ Finset.range (r + 2 + 1)).card := by
          have hcu := Finset.card_le_card hsub_inter
          rw [Finset.card_union_of_disjoint hdisj] at hcu
          omega
        omega
      · have hsub1 : ({r, r + 1} : Finset ℕ).filter (fun j => j ∈ S ∨ j + 1 ∈ S) ⊆ {r} := by
          intro j hj
          have hj1 : j ∈ ({r, r + 1} : Finset ℕ) := (Finset.mem_filter.mp hj).1
          have hj2 : j ∈ S ∨ j + 1 ∈ S := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj1 ⊢
          rcases hj1 with rfl | rfl
          · rfl
          · exact False.elim (hnew hj2)
        have hpair_le : (({r, r + 1} : Finset ℕ).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card ≤ 1 := by
          calc
            (({r, r + 1} : Finset ℕ).filter (fun j => j ∈ S ∨ j + 1 ∈ S)).card
                ≤ ({r} : Finset ℕ).card := Finset.card_le_card hsub1
            _ = 1 := Finset.card_singleton r
        have hmono : (S ∩ Finset.range (r + 1)).card ≤ (S ∩ Finset.range (r + 2 + 1)).card := by
          apply Finset.card_le_card
          intro x hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_inter.mp hx).2; omega)⟩
        omega

private lemma single_path_bound2 (k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range k)
    [DecidablePred (fun j => j ∉ S ∧ j + 1 ∉ S)] :
    k - 1 ≤ ((Finset.range (k - 1)).filter (fun j => j ∉ S ∧ j + 1 ∉ S)).card +
      (k - 1) / 2 + S.card := by
  cases k with
  | zero =>
    simp
  | succ m =>
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range m)
      (p := fun j => j ∉ S ∧ j + 1 ∉ S)
    rw [Finset.card_range] at hpart
    have hfeq : (Finset.range m).filter (fun j => ¬(j ∉ S ∧ j + 1 ∉ S)) =
        (Finset.range m).filter (fun j => j ∈ S ∨ j + 1 ∈ S) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hnot⟩
        refine ⟨hj, ?_⟩
        by_cases h1 : j ∈ S
        · exact Or.inl h1
        · right
          by_contra h2
          exact hnot ⟨h1, h2⟩
      · rintro ⟨hj, h1 | h2⟩
        · exact ⟨hj, fun h => h.1 h1⟩
        · exact ⟨hj, fun h => h.2 h2⟩
    have hbd := deleted_edges_le_half_add_card S m
    have hinter : S ∩ Finset.range (m + 1) = S := Finset.inter_eq_left.mpr hS
    rw [hinter] at hbd
    rw [hfeq] at hpart
    simp only [Nat.add_sub_cancel]
    omega

private lemma exists_budget_split {α : Type*} [DecidableEq α]
    (I : Finset α) (cap : α → ℕ) :
    ∀ e : ℕ, e ≤ ∑ i ∈ I, cap i →
      ∃ a : α → ℕ, (∀ i ∈ I, a i ≤ cap i) ∧ (∑ i ∈ I, a i) = e := by
  induction I using Finset.induction with
  | empty =>
    intro e he
    simp only [Finset.sum_empty] at he
    have he0 : e = 0 := by omega
    subst he0
    exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert x s hx ih =>
    intro e he
    rw [Finset.sum_insert hx] at he
    let ax : ℕ := min e (cap x)
    have hrem : e - ax ≤ ∑ i ∈ s, cap i := by omega
    obtain ⟨a', ha'le, ha'sum⟩ := ih (e - ax) hrem
    refine ⟨fun i => if i = x then ax else a' i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [ax]
      · have hne : i ≠ x := fun h => hx (h ▸ his)
        simp [hne, ha'le i his]
    · rw [Finset.sum_insert hx]
      simp only [ite_true]
      have hcongr : ∑ i ∈ s, (if i = x then ax else a' i) = ∑ i ∈ s, a' i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ x := fun h => hx (h ▸ hi)
        simp [hne]
      rw [hcongr, ha'sum]
      omega

private def oddSub (a : ℕ) : Finset ℕ :=
  (Finset.range a).image (fun t => 2 * t + 1)

private lemma oddSub_subset_range (k a : ℕ) (ha : a ≤ (k - 1) / 2) :
    oddSub a ⊆ Finset.range k := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
  rw [Finset.mem_range] at ht ⊢
  omega

private lemma oddSub_card (a : ℕ) : (oddSub a).card = a := by
  rw [oddSub, Finset.card_image_of_injective]
  · exact Finset.card_range a
  · intro x y hxy
    dsimp only at hxy
    omega

private lemma oddSub_rem_edges (k a : ℕ) (ha : a ≤ (k - 1) / 2)
    [DecidablePred (fun j => j ∉ oddSub a ∧ j + 1 ∉ oddSub a)] :
    ((Finset.range (k - 1)).filter (fun j => j ∉ oddSub a ∧ j + 1 ∉ oddSub a)).card =
      (k - 1) - 2 * a := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (k - 1))
    (p := fun j => j ∉ oddSub a ∧ j + 1 ∉ oddSub a)
  rw [Finset.card_range] at hpart
  have hkill : (Finset.range (k - 1)).filter (fun j => ¬(j ∉ oddSub a ∧ j + 1 ∉ oddSub a)) =
      Finset.range (2 * a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, oddSub, Finset.mem_image]
    constructor
    · rintro ⟨_, hnot⟩
      by_contra hge
      apply hnot
      constructor
      · rintro ⟨t, ht, hEq⟩
        omega
      · rintro ⟨t, ht, hEq⟩
        omega
    · intro hj
      refine ⟨by omega, ?_⟩
      intro ⟨h1, h2⟩
      by_cases hev : j % 2 = 0
      · exact h2 ⟨j / 2, by omega, by omega⟩
      · exact h1 ⟨j / 2, by omega, by omega⟩
  rw [hkill, Finset.card_range] at hpart
  omega

private def fullCover (k : ℕ) : Finset ℕ :=
  if (k - 1) % 2 = 1 then
    insert (2 * ((k - 1) / 2)) (oddSub ((k - 1) / 2))
  else
    oddSub ((k - 1) / 2)

private lemma even_notMem_oddSub (m a : ℕ) : 2 * m ∉ oddSub a := by
  intro h
  rcases Finset.mem_image.mp h with ⟨t, _, hEq⟩
  omega

private lemma fullCover_subset_range (k : ℕ) : fullCover k ⊆ Finset.range k := by
  unfold fullCover
  split_ifs with hmod
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [Finset.mem_range]
      omega
    · exact oddSub_subset_range k ((k - 1) / 2) le_rfl hx'
  · exact oddSub_subset_range k ((k - 1) / 2) le_rfl

private lemma fullCover_card (k : ℕ) :
    (fullCover k).card = (k - 1) / 2 + (k - 1) % 2 := by
  unfold fullCover
  split_ifs with hmod
  · rw [Finset.card_insert_of_notMem (even_notMem_oddSub _ _), oddSub_card, hmod]
  · rw [oddSub_card]
    omega

private lemma fullCover_kills_all (k : ℕ) (S : Finset ℕ) (hS : fullCover k ⊆ S)
    [DecidablePred (fun j => j ∉ S ∧ j + 1 ∉ S)] :
    ((Finset.range (k - 1)).filter (fun j => j ∉ S ∧ j + 1 ∉ S)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj hsurv
  rw [Finset.mem_range] at hj
  have hodd_sub : oddSub ((k - 1) / 2) ⊆ S := by
    intro x hx
    apply hS
    unfold fullCover
    split_ifs
    · exact Finset.mem_insert_of_mem hx
    · exact hx
  by_cases hjlt : j < 2 * ((k - 1) / 2)
  · by_cases hev : j % 2 = 0
    · exact hsurv.2 (hodd_sub (Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩))
    · exact hsurv.1 (hodd_sub (Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩))
  · have hmod : (k - 1) % 2 = 1 := by omega
    have hjeq : j = 2 * ((k - 1) / 2) := by omega
    have hjmem : j ∈ fullCover k := by
      unfold fullCover
      simp only [hmod, ↓reduceIte]
      rw [hjeq]
      exact Finset.mem_insert_self _ _
    exact hsurv.1 (hS hjmem)

theorem Conjectures.Goldbach.Hpz54sForest : (by
  classical
  exact
    ∀ (I : Finset ℕ) (n : ℕ → ℕ) (e : ℕ), e ≤ (∑ i ∈ I, n i) →
      let M := ∑ i ∈ I, (n i - 1)
      let H := ∑ i ∈ I, ((n i - 1) / 2)
      let E := fun D : ℕ → Finset ℕ => ∑ i ∈ I,
        ((Finset.range (n i - 1)).filter (fun j => j ∉ D i ∧ j+1 ∉ D i)).card
      IsLeast {s : ℕ | ∃ D : ℕ → Finset ℕ, (∀ i ∈ I, D i ⊆ Finset.range (n i)) ∧
        (∑ i ∈ I, (D i).card) = e ∧ E D = s} (max (M-2*e) (M-H-e))) := by
  intro I n e he M H E
  have h2H_le_M : 2 * H ≤ M := by
    have h1 : 2 * H = ∑ i ∈ I, 2 * ((n i - 1) / 2) := by
      dsimp only [H]
      rw [Finset.mul_sum]
    rw [h1]
    exact Finset.sum_le_sum (fun i _ => by omega)
  constructor
  · by_cases h1 : e ≤ H
    · obtain ⟨a, hale, hasum⟩ := exists_budget_split I (fun i => (n i - 1) / 2) e h1
      refine ⟨fun i => oddSub (a i), ?_, ?_, ?_⟩
      · intro i hi
        exact oddSub_subset_range (n i) (a i) (hale i hi)
      · calc
          ∑ i ∈ I, (oddSub (a i)).card = ∑ i ∈ I, a i :=
            Finset.sum_congr rfl (fun i _ => oddSub_card (a i))
          _ = e := hasum
      · have hE : E (fun i => oddSub (a i)) = ∑ i ∈ I, ((n i - 1) - 2 * a i) :=
          Finset.sum_congr rfl (fun i hi => oddSub_rem_edges (n i) (a i) (hale i hi))
        have hadd : (∑ i ∈ I, ((n i - 1) - 2 * a i)) + 2 * e = M := by
          have h2e : 2 * e = ∑ i ∈ I, 2 * a i := by
            rw [← hasum, Finset.mul_sum]
          rw [h2e, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i hi => by have := hale i hi; omega)
        rw [hE]
        omega
    · by_cases h2 : e ≤ M - H
      · have hmod_sum : ∑ i ∈ I, (n i - 1) % 2 = M - 2 * H := by
          have hadd : (∑ i ∈ I, (n i - 1) % 2) + 2 * H = M := by
            have h2H : 2 * H = ∑ i ∈ I, 2 * ((n i - 1) / 2) := by
              dsimp only [H]
              rw [Finset.mul_sum]
            rw [h2H, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by omega)
          omega
        have heH : e - H ≤ ∑ i ∈ I, (n i - 1) % 2 := by omega
        obtain ⟨b, hble, hbsum⟩ := exists_budget_split I (fun i => (n i - 1) % 2) (e - H) heH
        let D : ℕ → Finset ℕ := fun i =>
          if b i = 1 then fullCover (n i) else oddSub ((n i - 1) / 2)
        refine ⟨D, ?_, ?_, ?_⟩
        · intro i _
          dsimp only [D]
          split_ifs
          · exact fullCover_subset_range (n i)
          · exact oddSub_subset_range (n i) ((n i - 1) / 2) le_rfl
        · have hcard_sum : ∑ i ∈ I, (D i).card = ∑ i ∈ I, ((n i - 1) / 2 + b i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hbi := hble i hi
            dsimp only [D]
            split_ifs with hb1
            · rw [fullCover_card]
              omega
            · rw [oddSub_card]
              omega
          rw [hcard_sum, Finset.sum_add_distrib, hbsum]
          change H + (e - H) = e
          omega
        · have hE : E D = ∑ i ∈ I, ((n i - 1) % 2 - b i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hbi := hble i hi
            dsimp only [D]
            split_ifs with hb1
            · rw [fullCover_kills_all (n i) (fullCover (n i)) (Finset.Subset.refl _)]
              omega
            · rw [oddSub_rem_edges (n i) ((n i - 1) / 2) le_rfl]
              omega
          have hadd : (∑ i ∈ I, ((n i - 1) % 2 - b i)) + (e - H) = M - 2 * H := by
            rw [← hbsum, ← Finset.sum_add_distrib]
            rw [← hmod_sum]
            exact Finset.sum_congr rfl (fun i hi => by have := hble i hi; omega)
          rw [hE]
          omega
      · have hfc_sum : ∑ i ∈ I, (fullCover (n i)).card = M - H := by
          have hadd : (∑ i ∈ I, (fullCover (n i)).card) + H = M := by
            dsimp only [H, M]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [fullCover_card]
            omega
          omega
        let cap : ℕ → ℕ := fun i => (Finset.range (n i) \ fullCover (n i)).card
        have hcap_sum : ∑ i ∈ I, cap i = (∑ i ∈ I, n i) - (M - H) := by
          have hadd : (∑ i ∈ I, cap i) + (M - H) = ∑ i ∈ I, n i := by
            rw [← hfc_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [cap]
            have hsub := fullCover_subset_range (n i)
            rw [Finset.card_sdiff_add_card_eq_card hsub, Finset.card_range]
          omega
        have herem : e - (M - H) ≤ ∑ i ∈ I, cap i := by omega
        obtain ⟨c, hcle, hcsum⟩ := exists_budget_split I cap (e - (M - H)) herem
        have hex_sub : ∀ i : ℕ, ∃ C : Finset ℕ,
            (i ∈ I → C ⊆ Finset.range (n i) \ fullCover (n i) ∧ C.card = c i) := by
          intro i
          by_cases hi : i ∈ I
          · obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq (hcle i hi)
            exact ⟨C, fun _ => ⟨hCsub, hCcard⟩⟩
          · exact ⟨∅, fun h => False.elim (hi h)⟩
        let C : ℕ → Finset ℕ := fun i => Classical.choose (hex_sub i)
        have hC_spec : ∀ i ∈ I, C i ⊆ Finset.range (n i) \ fullCover (n i) ∧ (C i).card = c i :=
          fun i hi => Classical.choose_spec (hex_sub i) hi
        let D : ℕ → Finset ℕ := fun i => fullCover (n i) ∪ C i
        refine ⟨D, ?_, ?_, ?_⟩
        · intro i hi
          dsimp only [D]
          apply Finset.union_subset (fullCover_subset_range (n i))
          exact Finset.Subset.trans (hC_spec i hi).1 Finset.sdiff_subset
        · have hcard_sum : ∑ i ∈ I, (D i).card =
              (∑ i ∈ I, (fullCover (n i)).card) + ∑ i ∈ I, c i := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            dsimp only [D]
            have hdisj : Disjoint (fullCover (n i)) (C i) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact (Finset.mem_sdiff.mp ((hC_spec i hi).1 hx2)).2 hx1
            rw [Finset.card_union_of_disjoint hdisj, (hC_spec i hi).2]
          rw [hcard_sum, hfc_sum, hcsum]
          omega
        · have hE : E D = 0 := by
            dsimp only [E]
            apply Finset.sum_eq_zero
            intro i _
            exact fullCover_kills_all (n i) (D i) Finset.subset_union_left
          rw [hE]
          omega
  · rintro s ⟨D, hDsub, hDcard, rfl⟩
    have hlb1 : M ≤ E D + 2 * e := by
      calc
        M = ∑ i ∈ I, (n i - 1) := rfl
        _ ≤ ∑ i ∈ I,
              (((Finset.range (n i - 1)).filter (fun j => j ∉ D i ∧ j + 1 ∉ D i)).card +
                2 * (D i).card) :=
          Finset.sum_le_sum (fun i _ => single_path_bound1 (n i) (D i))
        _ = E D + ∑ i ∈ I, 2 * (D i).card := Finset.sum_add_distrib
        _ = E D + 2 * e := by rw [← Finset.mul_sum, hDcard]
    have hlb2 : M ≤ E D + H + e := by
      calc
        M = ∑ i ∈ I, (n i - 1) := rfl
        _ ≤ ∑ i ∈ I,
              (((Finset.range (n i - 1)).filter (fun j => j ∉ D i ∧ j + 1 ∉ D i)).card +
                (n i - 1) / 2 + (D i).card) :=
          Finset.sum_le_sum (fun i hi => single_path_bound2 (n i) (D i) (hDsub i hi))
        _ = (∑ i ∈ I,
              (((Finset.range (n i - 1)).filter (fun j => j ∉ D i ∧ j + 1 ∉ D i)).card +
                (n i - 1) / 2)) + ∑ i ∈ I, (D i).card := Finset.sum_add_distrib
        _ = E D + H + e := by rw [Finset.sum_add_distrib, hDcard]
    exact max_le (by omega) (by omega)
