import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Goldbach.Hpz65aChains : (by
  classical
  exact
    ∀ (a b : ℕ) (S : Finset ℕ) (F : Finset (Finset ℕ)), a < b → a ∉ S → b ∉ S →
      (∀ A ∈ F, ∃ x ∈ S, ∃ y ∈ S, x < y ∧ A = {a,b,x,y} ∧
        (a+b = x+y ∨ a+y = b+x)) →
      F.card ≤ S.card / 2 + (S.card - (S.image (fun x => x % (b-a))).card)) := by
  classical
  intro a b S F hab haS hbS hF
  set d : ℕ := b - a
  have hd_pos : 0 < d := by omega
  let F1 : Finset (Finset ℕ) :=
    F.filter (fun A => ∃ x ∈ S, ∃ y ∈ S, x < y ∧ A = {a, b, x, y} ∧ a + b = x + y)
  let F2 : Finset (Finset ℕ) :=
    F.filter (fun A => ∃ x ∈ S, ∃ y ∈ S, x < y ∧ A = {a, b, x, y} ∧ a + y = b + x)
  have hF_sub : F ⊆ F1 ∪ F2 := by
    intro A hA
    rcases hF A hA with ⟨x, hx, y, hy, hxy, hEq, hcase | hcase⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, x, hx, y, hy, hxy, hEq, hcase⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, x, hx, y, hy, hxy, hEq, hcase⟩)
  have hF_card : F.card ≤ F1.card + F2.card :=
    (Finset.card_le_card hF_sub).trans (Finset.card_union_le F1 F2)
  have hsdiff_eq : ∀ {x y : ℕ}, x ∈ S → y ∈ S → ({a, b, x, y} : Finset ℕ) \ {a, b} = {x, y} := by
    intro x y hx hy
    have hxa : x ≠ a := fun h => haS (h ▸ hx)
    have hxb : x ≠ b := fun h => hbS (h ▸ hx)
    have hya : y ≠ a := fun h => haS (h ▸ hy)
    have hyb : y ≠ b := fun h => hbS (h ▸ hy)
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact (hnot (Or.inr rfl)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rintro (h | h); exact hxa h; exact hxb h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rintro (h | h); exact hya h; exact hyb h⟩
  have hF1_le : F1.card ≤ S.card / 2 := by
    have hdisj : Set.PairwiseDisjoint (↑F1 : Set (Finset ℕ)) (fun A => A \ {a, b}) := by
      intro A1 hA1 A2 hA2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases (Finset.mem_filter.mp hA1).2 with ⟨x1, hx1, y1, hy1, hxy1, hEq1, hsum1⟩
      rcases (Finset.mem_filter.mp hA2).2 with ⟨x2, hx2, y2, hy2, hxy2, hEq2, hsum2⟩
      rw [hEq1, hsdiff_eq hx1 hy1] at hz1
      rw [hEq2, hsdiff_eq hx2 hy2] at hz2
      have hpair1 : ({x1, y1} : Finset ℕ) = {z, a + b - z} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · have hy1_eq : y1 = a + b - z := by omega
          rw [hy1_eq]
        · have hx1_eq : x1 = a + b - z := by omega
          rw [hx1_eq, Finset.pair_comm]
      have hpair2 : ({x2, y2} : Finset ℕ) = {z, a + b - z} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl
        · have hy2_eq : y2 = a + b - z := by omega
          rw [hy2_eq]
        · have hx2_eq : x2 = a + b - z := by omega
          rw [hx2_eq, Finset.pair_comm]
      have hEq12 : A1 = A2 := by
        have h1 : A1 = {a, b} ∪ {x1, y1} := by
          rw [hEq1]
          ext u
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have h2 : A2 = {a, b} ∪ {x2, y2} := by
          rw [hEq2]
          ext u
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [h1, h2, hpair1, hpair2]
      exact hne hEq12
    have hsubS : F1.biUnion (fun A => A \ {a, b}) ⊆ S := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      rcases (Finset.mem_filter.mp hA).2 with ⟨x, hx, y, hy, _, hEq, _⟩
      rw [hEq, hsdiff_eq hx hy] at hzA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
      rcases hzA with rfl | rfl
      · exact hx
      · exact hy
    have hcard_each : ∀ A ∈ F1, (A \ {a, b}).card = 2 := by
      intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨x, hx, y, hy, hxy, hEq, _⟩
      rw [hEq, hsdiff_eq hx hy, Finset.card_pair (ne_of_lt hxy)]
    have h2 : 2 * F1.card ≤ S.card := by
      calc
        2 * F1.card = F1.card * 2 := by omega
        _ = ∑ A ∈ F1, (A \ {a, b}).card := by
          rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, Nat.nsmul_eq_mul]
        _ = (F1.biUnion (fun A => A \ {a, b})).card := (Finset.card_biUnion hdisj).symm
        _ ≤ S.card := Finset.card_le_card hsubS
    omega
  have hF2_le : F2.card ≤ S.card - (S.image (fun x => x % d)).card := by
    let S_nonmin : Finset ℕ := S.filter (fun y => ∃ x ∈ S, x < y ∧ x % d = y % d)
    have hF2_nonempty : ∀ A ∈ F2, (A \ {a, b}).Nonempty := by
      intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨x, hx, y, hy, _, hEq, _⟩
      rw [hEq, hsdiff_eq hx hy]
      exact ⟨x, Finset.mem_insert_self x {y}⟩
    have hmax_eq : ∀ (A : Finset ℕ) (hA : A ∈ F2), ∀ x ∈ S, ∀ y ∈ S, x < y → A = {a, b, x, y} →
        (A \ {a, b}).max' (hF2_nonempty A hA) = y := by
      intro A hA x hx y hy hxy hEq
      have h1 : A \ {a, b} = {x, y} := by rw [hEq, hsdiff_eq hx hy]
      have hle : ∀ u ∈ A \ {a, b}, u ≤ y := by
        intro u hu
        rw [h1] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> omega
      have hmem : y ∈ A \ {a, b} := by
        rw [h1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      exact le_antisymm (Finset.max'_le _ _ _ hle) (Finset.le_max' _ _ hmem)
    let phi : Finset ℕ → ℕ := fun A =>
      if h : (A \ {a, b}).Nonempty then (A \ {a, b}).max' h else 0
    have hphi_maps : ∀ A ∈ F2, phi A ∈ S_nonmin := by
      intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨x, hx, y, hy, hxy, hEq, hdiff⟩
      have hne := hF2_nonempty A hA
      have hphi_val : phi A = y := by
        dsimp only [phi]
        simp only [hne, ↓reduceDIte]
        exact hmax_eq A hA x hx y hy hxy hEq
      rw [hphi_val]
      refine Finset.mem_filter.mpr ⟨hy, x, hx, hxy, ?_⟩
      have hy_eq : y = x + d := by omega
      rw [hy_eq, Nat.add_mod_right]
    have hphi_inj : Set.InjOn phi (↑F2 : Set (Finset ℕ)) := by
      intro A1 hA1 A2 hA2 hEq_phi
      rcases (Finset.mem_filter.mp hA1).2 with ⟨x1, hx1, y1, hy1, hxy1, hEq1, hdiff1⟩
      rcases (Finset.mem_filter.mp hA2).2 with ⟨x2, hx2, y2, hy2, hxy2, hEq2, hdiff2⟩
      have h1 : phi A1 = y1 := by
        dsimp only [phi]
        simp only [hF2_nonempty A1 hA1, ↓reduceDIte]
        exact hmax_eq A1 hA1 x1 hx1 y1 hy1 hxy1 hEq1
      have h2 : phi A2 = y2 := by
        dsimp only [phi]
        simp only [hF2_nonempty A2 hA2, ↓reduceDIte]
        exact hmax_eq A2 hA2 x2 hx2 y2 hy2 hxy2 hEq2
      have hy12 : y1 = y2 := by rw [← h1, ← h2, hEq_phi]
      have hx12 : x1 = x2 := by omega
      rw [hEq1, hEq2, hx12, hy12]
    have hF2_le_nonmin : F2.card ≤ S_nonmin.card :=
      Finset.card_le_card_of_injOn phi hphi_maps hphi_inj
    have himg_sub : S.image (fun z => z % d) ⊆ (S \ S_nonmin).image (fun z => z % d) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨z, hz, rfl⟩
      let T : Finset ℕ := S.filter (fun u => u % d = z % d)
      have hT_ne : T.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
      let m := T.min' hT_ne
      have hmT : m ∈ T := Finset.min'_mem T hT_ne
      have hmS : m ∈ S := (Finset.mem_filter.mp hmT).1
      have hmMod : m % d = z % d := (Finset.mem_filter.mp hmT).2
      have hm_not : m ∉ S_nonmin := by
        intro hm_in
        rcases (Finset.mem_filter.mp hm_in).2 with ⟨x, hxS, hxm, hxMod⟩
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, hxMod.trans hmMod⟩
        have hle : m ≤ x := Finset.min'_le T x hxT
        omega
      exact Finset.mem_image.mpr ⟨m, Finset.mem_sdiff.mpr ⟨hmS, hm_not⟩, hmMod⟩
    have himg_le : (S.image (fun z => z % d)).card ≤ (S \ S_nonmin).card :=
      (Finset.card_le_card himg_sub).trans Finset.card_image_le
    have hsplit : (S \ S_nonmin).card + S_nonmin.card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
    omega
  omega
