import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

theorem Conjectures.Goldbach.Hpz60mCut : (by
  classical
  exact
    ∀ (P N : Finset ℕ), Disjoint P N →
      let valid := fun S : Finset (ℕ × ℕ) =>
        (∀ e ∈ S, e.1 ∈ P ∧ e.2 ∈ N ∧ e.1 < e.2) ∧
        (∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.2 = f.2) → e = f)
      let stable := fun S : Finset (ℕ × ℕ) =>
        ∀ x ∈ P, ∀ y ∈ N, x < y →
          ∃ e ∈ S, (e.1 = x ∧ e.2 ≤ y) ∨ (e.2 = y ∧ x ≤ e.1)
      ∀ S, valid S → stable S →
        (∃ t : ℕ, S.card = (P.filter (fun x => x < t)).card +
          (N.filter (fun y => t ≤ y)).card) ∧
        ∀ T, valid T → T.card ≤ S.card) := by
  classical
  intro P N hdisj valid stable S hSv hSs
  have hcut_upper : ∀ t : ℕ, ∀ T : Finset (ℕ × ℕ), valid T →
      T.card ≤ (P.filter (fun x => x < t)).card + (N.filter (fun y => t ≤ y)).card := by
    intro t T hTv
    let T1 := T.filter (fun e => e.1 < t)
    let T2 := T.filter (fun e => ¬ e.1 < t)
    have hTsplit : T.card = T1.card + T2.card := (Finset.card_filter_add_card_filter_not _).symm
    have h1 : T1.card ≤ (P.filter (fun x => x < t)).card := by
      have himg : T1.image Prod.fst ⊆ P.filter (fun x => x < t) := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have heT := (Finset.mem_filter.mp he).1
        have helt := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨(hTv.1 e heT).1, helt⟩
      have hinj : Set.InjOn Prod.fst (T1 : Set (ℕ × ℕ)) := by
        intro e he f hf hfst
        exact hTv.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 (Or.inl hfst)
      calc T1.card = (T1.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (P.filter (fun x => x < t)).card := Finset.card_le_card himg
    have h2 : T2.card ≤ (N.filter (fun y => t ≤ y)).card := by
      have himg : T2.image Prod.snd ⊆ N.filter (fun y => t ≤ y) := by
        intro y hy
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
        have heT := (Finset.mem_filter.mp he).1
        have hege : t ≤ e.1 := Nat.le_of_not_lt (Finset.mem_filter.mp he).2
        have hprop := hTv.1 e heT
        exact Finset.mem_filter.mpr ⟨hprop.2.1, le_trans hege hprop.2.2.le⟩
      have hinj : Set.InjOn Prod.snd (T2 : Set (ℕ × ℕ)) := by
        intro e he f hf hsnd
        exact hTv.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 (Or.inr hsnd)
      calc T2.card = (T2.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (N.filter (fun y => t ≤ y)).card := Finset.card_le_card himg
    omega
  have hex_cut : ∃ t : ℕ, S.card =
      (P.filter (fun x => x < t)).card + (N.filter (fun y => t ≤ y)).card := by
    let UN := N \ S.image Prod.snd
    by_cases hUN : UN.Nonempty
    · let y0 := UN.max' hUN
      have hy0_mem : y0 ∈ UN := Finset.max'_mem UN hUN
      have hy0_N : y0 ∈ N := (Finset.mem_sdiff.mp hy0_mem).1
      have hy0_unmatched : ∀ e ∈ S, e.2 ≠ y0 := by
        intro e he h2
        exact (Finset.mem_sdiff.mp hy0_mem).2 (Finset.mem_image.mpr ⟨e, he, h2⟩)
      refine ⟨y0 + 1, ?_⟩
      let S1 := S.filter (fun e => e.1 < y0 + 1)
      let S2 := S.filter (fun e => ¬ e.1 < y0 + 1)
      have hSsplit : S.card = S1.card + S2.card := (Finset.card_filter_add_card_filter_not _).symm
      have hnocross : ∀ e ∈ S, e.1 < y0 + 1 → e.2 < y0 + 1 := by
        intro e he h1
        have hprop := hSv.1 e he
        have hne : e.1 ≠ y0 := fun heq => Finset.disjoint_left.mp hdisj hprop.1 (heq ▸ hy0_N)
        have hlt : e.1 < y0 := by omega
        obtain ⟨e', he'S, hbranch⟩ := hSs e.1 hprop.1 y0 hy0_N hlt
        rcases hbranch with ⟨h1', h2'⟩ | ⟨h2', _⟩
        · have heq : e' = e := hSv.2 e' he'S e he (Or.inl h1')
          rw [← heq]
          omega
        · exact absurd h2' (hy0_unmatched e' he'S)
      have h1 : S1.card = (P.filter (fun x => x < y0 + 1)).card := by
        have hinj : Set.InjOn Prod.fst (S1 : Set (ℕ × ℕ)) := by
          intro e he f hf hfst
          exact hSv.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 (Or.inl hfst)
        rw [← Finset.card_image_of_injOn hinj]
        congr 1
        ext x
        dsimp only [S1]
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨e, ⟨heS, helt⟩, rfl⟩
          exact ⟨(hSv.1 e heS).1, helt⟩
        · rintro ⟨hxP, hxlt⟩
          have hne : x ≠ y0 := fun heq => Finset.disjoint_left.mp hdisj hxP (heq ▸ hy0_N)
          have hlt : x < y0 := by omega
          obtain ⟨e, heS, hbranch⟩ := hSs x hxP y0 hy0_N hlt
          rcases hbranch with ⟨h1', _⟩ | ⟨h2', _⟩
          · exact ⟨e, ⟨heS, h1' ▸ hxlt⟩, h1'⟩
          · exact absurd h2' (hy0_unmatched e heS)
      have h2 : S2.card = (N.filter (fun y => y0 + 1 ≤ y)).card := by
        have hinj : Set.InjOn Prod.snd (S2 : Set (ℕ × ℕ)) := by
          intro e he f hf hsnd
          exact hSv.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 (Or.inr hsnd)
        rw [← Finset.card_image_of_injOn hinj]
        congr 1
        ext y
        dsimp only [S2]
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨e, ⟨heS, hnotlt⟩, rfl⟩
          have hprop := hSv.1 e heS
          exact ⟨hprop.2.1, by omega⟩
        · rintro ⟨hyN, hyge⟩
          have hy_not_UN : y ∉ UN := by
            intro hyUN
            have hle := Finset.le_max' UN y hyUN
            omega
          have hy_img : y ∈ S.image Prod.snd := by
            by_contra hnot
            exact hy_not_UN (Finset.mem_sdiff.mpr ⟨hyN, hnot⟩)
          obtain ⟨e, heS, he2⟩ := Finset.mem_image.mp hy_img
          have hnotlt : ¬ e.1 < y0 + 1 := by
            intro hlt
            have hlt2 := hnocross e heS hlt
            omega
          exact ⟨e, ⟨heS, hnotlt⟩, he2⟩
      omega
    · refine ⟨0, ?_⟩
      have hUN_empty : UN = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUN
      have hNsub : N ⊆ S.image Prod.snd := Finset.sdiff_eq_empty_iff_subset.mp hUN_empty
      have himg_sub : S.image Prod.snd ⊆ N := by
        intro y hy
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
        exact (hSv.1 e he).2.1
      have heqN : S.image Prod.snd = N := Finset.Subset.antisymm himg_sub hNsub
      have hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) := by
        intro e he f hf hsnd
        exact hSv.2 e he f hf (Or.inr hsnd)
      have hScard : S.card = N.card := by
        rw [← Finset.card_image_of_injOn hinj, heqN]
      have hP0 : P.filter (fun x => x < 0) = ∅ := by ext x; simp
      have hN0 : N.filter (fun y => 0 ≤ y) = N := by ext y; simp
      rw [hP0, hN0, Finset.card_empty, zero_add, hScard]
  refine ⟨hex_cut, ?_⟩
  obtain ⟨t, ht⟩ := hex_cut
  intro T hTv
  rw [ht]
  exact hcut_upper t T hTv
