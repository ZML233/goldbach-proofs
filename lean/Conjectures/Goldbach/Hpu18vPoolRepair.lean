import Mathlib

theorem Conjectures.Goldbach.Hpu18vPoolRepair : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)) (r s b m : ℕ)
        (Q : Fin m → Finset ℕ) (y : Fin m → Prop),
      F.card ≤ s → (∀ e ∈ F, e ⊆ X ∧ e.Nonempty ∧ e.card ≤ r) →
      (∀ e ∈ F, ∀ f ∈ F, e ⊆ f → e = f) →
      (∀ i, Q i ⊆ X) →
      (∀ A ⊆ X, ∀ B ⊆ X, A.card ≤ r → B.card ≤ s → Disjoint A B →
        2 * b < (Finset.univ.filter (fun i => A ⊆ Q i ∧ Disjoint B (Q i))).card) →
      (Finset.univ.filter (fun i => ¬ (y i ↔ ∃ e ∈ F, e ⊆ Q i))).card ≤ b →
      let C := X.powerset.filter (fun A => A.card ≤ r ∧
        (Finset.univ.filter (fun i => A ⊆ Q i ∧ ¬ y i)).card ≤ b)
      C.filter (fun A => ∀ B ∈ C, B ⊆ A → A = B) = F) := by
  classical
  intro X F r s b m Q y
  intro hFs hFprops hFanti hQX hsep hmis
  let C : Finset (Finset ℕ) := X.powerset.filter (fun A => A.card ≤ r ∧
    (Finset.univ.filter (fun i => A ⊆ Q i ∧ ¬ y i)).card ≤ b)
  change C.filter (fun A => ∀ B ∈ C, B ⊆ A → A = B) = F
  have hF_sub_C : ∀ e ∈ F, e ∈ C := by
    intro e heF
    dsimp only [C]
    rw [Finset.mem_filter]
    have hepow : e ∈ X.powerset := by
      rw [Finset.mem_powerset]
      exact (hFprops e heF).1
    have hecard : e.card ≤ r := (hFprops e heF).2.2
    have hNle : (Finset.univ.filter (fun i => e ⊆ Q i ∧ ¬ y i)).card ≤ b := by
      calc
        (Finset.univ.filter (fun i => e ⊆ Q i ∧ ¬ y i)).card
            ≤ (Finset.univ.filter (fun i => ¬ (y i ↔ ∃ f ∈ F, f ⊆ Q i))).card := by
                apply Finset.card_le_card
                intro i hi
                rw [Finset.mem_filter] at hi ⊢
                obtain ⟨_, hrest⟩ := hi
                obtain ⟨heQ, hny⟩ := hrest
                refine ⟨Finset.mem_univ _, ?_⟩
                intro hiff
                exact hny (hiff.mpr ⟨e, heF, heQ⟩)
        _ ≤ b := hmis
    exact ⟨hepow, hecard, hNle⟩
  have hC_contains_F : ∀ A ∈ C, ∃ e ∈ F, e ⊆ A := by
    intro A hA
    by_contra hno
    dsimp only [C] at hA
    rw [Finset.mem_filter] at hA
    rw [Finset.mem_powerset] at hA
    obtain ⟨hAX, hrest⟩ := hA
    obtain ⟨hAcard, hNbad⟩ := hrest
    let N : Finset (Fin m) := Finset.univ.filter (fun i => A ⊆ Q i ∧ ¬ y i)
    have hNcard : N.card ≤ b := by simpa only [N] using hNbad
    have hwit : ∀ e ∈ F, ∃ x, x ∈ e ∧ x ∉ A := by
      intro e heF
      by_contra hwex
      apply hno
      refine ⟨e, heF, ?_⟩
      intro x hxe
      by_contra hxA
      exact hwex ⟨x, hxe, hxA⟩
    let w : ∀ e, e ∈ F → ℕ := fun e he => Classical.choose (hwit e he)
    have hw_mem : ∀ e he, w e he ∈ e := fun e he =>
      (Classical.choose_spec (hwit e he)).1
    have hw_notA : ∀ e he, w e he ∉ A := fun e he =>
      (Classical.choose_spec (hwit e he)).2
    let E : Finset ℕ := F.attach.image (fun e : {e // e ∈ F} => w e.1 e.2)
    have hEX : E ⊆ X := by
      intro x hx
      dsimp only [E] at hx
      rw [Finset.mem_image] at hx
      obtain ⟨e, heA, rfl⟩ := hx
      exact (hFprops e.1 e.2).1 (hw_mem e.1 e.2)
    have hEcard : E.card ≤ s := by
      calc
        E.card ≤ F.attach.card := by
          dsimp only [E]
          exact Finset.card_image_le
        _ = F.card := by simp
        _ ≤ s := hFs
    have hdisj : Disjoint A E := by
      rw [Finset.disjoint_left]
      intro x hxA hxE
      dsimp only [E] at hxE
      rw [Finset.mem_image] at hxE
      obtain ⟨e, heA, rfl⟩ := hxE
      exact hw_notA e.1 e.2 hxA
    let S : Finset (Fin m) := Finset.univ.filter
      (fun i => A ⊆ Q i ∧ Disjoint E (Q i))
    have hSgt : 2 * b < S.card := by
      have h := hsep A hAX E hEX hAcard hEcard hdisj
      simpa only [S] using h
    let M : Finset (Fin m) := Finset.univ.filter
      (fun i => ¬ (y i ↔ ∃ e ∈ F, e ⊆ Q i))
    have hMle : M.card ≤ b := by simpa only [M] using hmis
    have hS_sub : S ⊆ N ∪ M := by
      intro i hiS
      dsimp only [S] at hiS
      rw [Finset.mem_filter] at hiS
      obtain ⟨_, hrest⟩ := hiS
      obtain ⟨hAQ, hDisj⟩ := hrest
      by_cases hy : y i
      · apply Finset.mem_union_right
        dsimp only [M]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hiff
        have hex : ∃ e ∈ F, e ⊆ Q i := hiff.mp hy
        obtain ⟨e, heF, heQ⟩ := hex
        have hxE : w e heF ∈ E := by
          dsimp only [E]
          rw [Finset.mem_image]
          exact ⟨⟨e, heF⟩, by simp, rfl⟩
        have hxQ : w e heF ∈ Q i := heQ (hw_mem e heF)
        rw [Finset.disjoint_left] at hDisj
        exact (hDisj hxE) hxQ
      · apply Finset.mem_union_left
        dsimp only [N]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hAQ, hy⟩
    have hleS : S.card ≤ N.card + M.card :=
      le_trans (Finset.card_le_card hS_sub) (Finset.card_union_le N M)
    omega
  ext A
  constructor
  · intro hAmin
    rw [Finset.mem_filter] at hAmin
    obtain ⟨hAC, hmin⟩ := hAmin
    obtain ⟨e, heF, heA⟩ := hC_contains_F A hAC
    have heC : e ∈ C := hF_sub_C e heF
    have hAeqe : A = e := hmin e heC heA
    rw [hAeqe]
    exact heF
  · intro hAF
    rw [Finset.mem_filter]
    refine ⟨hF_sub_C A hAF, ?_⟩
    intro B hBC hBA
    obtain ⟨f, hfF, hfB⟩ := hC_contains_F B hBC
    have hfA : f ⊆ A := fun x hx => hBA (hfB hx)
    have hf_eq_A : f = A := hFanti f hfF A hAF hfA
    rw [← hf_eq_A] at hBA
    rw [← hf_eq_A]
    exact Finset.Subset.antisymm hfB hBA

