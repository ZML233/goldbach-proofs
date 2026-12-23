import Mathlib

open Finset

namespace RainbowProof

private lemma rainbow_generic (G : Finset ℕ) :
    ∀ H : Finset ℕ,
      (∀ d ∈ H, 0 < d ∧ 4 * H.card ≤ (G.filter (fun x => x + d ∈ G)).card + 3) →
      ∃ f : ℕ → ℕ,
        (∀ d ∈ H, f d ∈ G.filter (fun x => x + d ∈ G)) ∧
        ∀ d ∈ H, ∀ e ∈ H, d ≠ e →
          Disjoint ({f d, f d + d} : Finset ℕ) {f e, f e + e} := by
  classical
  intro H
  induction H using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro d hd
        simp at hd
      · intro d hd
        simp at hd
  | @insert a s ha ih =>
      intro hH
      have hs : ∀ e ∈ s, 0 < e ∧ 4 * s.card ≤ (G.filter (fun x => x + e ∈ G)).card + 3 := by
        intro e he
        have he' : e ∈ insert a s := Finset.mem_insert_of_mem he
        have h := hH e he'
        have hcard : s.card ≤ (insert a s).card := Finset.card_le_card (Finset.subset_insert a s)
        refine ⟨h.1, ?_⟩
        have h4 : 4 * s.card ≤ 4 * (insert a s).card := Nat.mul_le_mul_left 4 hcard
        omega
      obtain ⟨f', hf'mem, hf'disj⟩ := ih hs
      let U : Finset ℕ := s.biUnion (fun e => ({f' e, f' e + e} : Finset ℕ))
      have hUbound : U.card ≤ 2 * s.card := by
        calc U.card ≤ ∑ e ∈ s, (({f' e, f' e + e} : Finset ℕ).card) := Finset.card_biUnion_le
          _ ≤ ∑ e ∈ s, 2 := by
              apply Finset.sum_le_sum
              intro e he
              exact Finset.card_le_two
          _ = 2 * s.card := by
              rw [Finset.sum_const, smul_eq_mul]
              ring
      let Ea := G.filter (fun x => x + a ∈ G)
      let B := Ea.filter (fun x => x ∈ U ∨ x + a ∈ U)
      have hBbound : B.card ≤ 2 * U.card := by
        let S1 := Ea.filter (fun x => x ∈ U)
        let S2 := Ea.filter (fun x => x + a ∈ U)
        have hsub : B ⊆ S1 ∪ S2 := by
          intro x hx
          rcases (Finset.mem_filter.mp hx) with ⟨hxE, hxU⟩
          rcases hxU with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxE, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxE, h⟩)
        have h1 : S1.card ≤ U.card := by
          apply Finset.card_le_card
          intro x hx
          exact (Finset.mem_filter.mp hx).2
        have h2 : S2.card ≤ U.card := by
          have himg : S2.image (fun x => x + a) ⊆ U := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact (Finset.mem_filter.mp hx).2
          have hinj : Function.Injective (fun x : ℕ => x + a) := fun x y h => Nat.add_right_cancel h
          calc S2.card = (S2.image (fun x => x + a)).card := (Finset.card_image_of_injective S2 hinj).symm
            _ ≤ U.card := Finset.card_le_card himg
        calc B.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
          _ ≤ S1.card + S2.card := Finset.card_union_le _ _
          _ ≤ U.card + U.card := Nat.add_le_add h1 h2
          _ = 2 * U.card := by ring
      -- derive |B| < |Ea|
      have hEa_large : 4 * (insert a s).card ≤ Ea.card + 3 :=
        (hH a (Finset.mem_insert_self a s)).2
      have hcard_insert : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hBlt : B.card < Ea.card := by
        have h2U : 2 * U.card ≤ 4 * s.card := by
          have := Nat.mul_le_mul_left 2 hUbound
          omega
        have hBle : B.card ≤ 4 * s.card := hBbound.trans h2U
        omega
      have hnotsub : ¬ (Ea ⊆ B) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨x, hxEa, hxB⟩ := Finset.not_subset.mp hnotsub
      have hxnotU : x ∉ U ∧ x + a ∉ U := by
        constructor
        · intro hxU
          exact hxB (Finset.mem_filter.mpr ⟨hxEa, Or.inl hxU⟩)
        · intro hxU
          exact hxB (Finset.mem_filter.mpr ⟨hxEa, Or.inr hxU⟩)
      let f : ℕ → ℕ := fun d => if d = a then x else f' d
      have hfa : f a = x := by simp [f]
      have hfs : ∀ e ∈ s, f e = f' e := by
        intro e he
        have hne : e ≠ a := fun h => ha (h ▸ he)
        simp [f, hne]
      refine ⟨f, ?_, ?_⟩
      · intro d hd
        by_cases hda : d = a
        · subst d
          show f a ∈ Ea
          rw [hfa]; exact hxEa
        · have hds : d ∈ s := (Finset.mem_insert.mp hd).resolve_left hda
          have hfe : f d = f' d := hfs d hds
          rw [hfe]
          exact hf'mem d hds
      · intro d hd e he hde
        by_cases hda : d = a
        · subst d
          by_cases hea : e = a
          · exact absurd hea.symm hde
          · have hes : e ∈ s := (Finset.mem_insert.mp he).resolve_left hea
            have hfe : f e = f' e := hfs e hes
            rw [hfa, hfe]
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
            have hyU : y ∈ U := by
              rcases hy2 with h | h
              · subst h; exact Finset.mem_biUnion.mpr ⟨e, hes, by simp⟩
              · subst h; exact Finset.mem_biUnion.mpr ⟨e, hes, by simp⟩
            rcases hy1 with h | h
            · subst h; exact hxnotU.1 hyU
            · subst h; exact hxnotU.2 hyU
        · have hds : d ∈ s := (Finset.mem_insert.mp hd).resolve_left hda
          by_cases hea : e = a
          · subst e
            have hfd : f d = f' d := hfs d hds
            rw [hfd, hfa]
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
            have hyU : y ∈ U := by
              rcases hy1 with h | h
              · subst h; exact Finset.mem_biUnion.mpr ⟨d, hds, by simp⟩
              · subst h; exact Finset.mem_biUnion.mpr ⟨d, hds, by simp⟩
            rcases hy2 with h | h
            · subst h; exact hxnotU.1 hyU
            · subst h; exact hxnotU.2 hyU
          · have hes : e ∈ s := (Finset.mem_insert.mp he).resolve_left hea
            have hfd : f d = f' d := hfs d hds
            have hfe : f e = f' e := hfs e hes
            rw [hfd, hfe]
            exact hf'disj d hds e hes hde

end RainbowProof

theorem Conjectures.Goldbach.ExplorepHRainbowGapMarriage : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let G := (Finset.range N).filter (fun x => 3 < x ∧ 2*x < N ∧ x.Prime ∧ (N-x).Prime)
    let E := fun h : ℕ => G.filter (fun x => x+h ∈ G)
    ∀ H : Finset ℕ, (∀ d ∈ H, 0 < d ∧ 4 * H.card ≤ (E d).card + 3) →
    ∃ f : ℕ → ℕ, (∀ d ∈ H, f d ∈ E d) ∧
      ∀ d ∈ H, ∀ e ∈ H, d ≠ e → Disjoint ({f d, f d+d} : Finset ℕ) {f e, f e+e}) := by
  classical
  intro N hN heven
  dsimp only
  intro H hH
  exact RainbowProof.rainbow_generic _ H hH
