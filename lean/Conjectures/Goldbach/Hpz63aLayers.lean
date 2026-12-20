import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

private def Proper {m n b : ℕ} (E : Finset (Fin m × Fin n)) (f : Fin m × Fin n → Fin b) : Prop :=
  ∀ e ∈ E, ∀ g ∈ E, f e = f g → (e.1 = g.1 ∨ e.2 = g.2) → e = g

private def IsMatching {m n : ℕ} (M : Finset (Fin m × Fin n)) : Prop :=
  ∀ e ∈ M, ∀ g ∈ M, (e.1 = g.1 ∨ e.2 = g.2) → e = g

private def kempeL {m n : ℕ} (E1 E2 : Finset (Fin m × Fin n)) (x0 : Fin m) : ℕ → Finset (Fin m)
  | 0 => {x0}
  | k + 1 =>
    let prev := kempeL E1 E2 x0 k
    let R := (E1.filter (fun e => e.1 ∈ prev)).image Prod.snd
    prev ∪ (E2.filter (fun e => e.2 ∈ R)).image Prod.fst

private lemma kempeL_mono {m n : ℕ} (E1 E2 : Finset (Fin m × Fin n)) (x0 : Fin m) :
    ∀ k : ℕ, kempeL E1 E2 x0 k ⊆ kempeL E1 E2 x0 (k + 1) := by
  intro k
  dsimp only [kempeL]
  exact Finset.subset_union_left

private lemma kempeL_mono_le {m n : ℕ} (E1 E2 : Finset (Fin m × Fin n)) (x0 : Fin m) :
    ∀ a b : ℕ, a ≤ b → kempeL E1 E2 x0 a ⊆ kempeL E1 E2 x0 b := by
  intro a b hab
  induction hab with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih => exact Finset.Subset.trans ih (kempeL_mono E1 E2 x0 k)

private lemma kempeL_eq_succ_of_eq {m n : ℕ} (E1 E2 : Finset (Fin m × Fin n)) (x0 : Fin m)
    (k : ℕ) (h : kempeL E1 E2 x0 (k + 1) = kempeL E1 E2 x0 k) :
    ∀ j : ℕ, kempeL E1 E2 x0 (k + j) = kempeL E1 E2 x0 k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : k + (j + 1) = (k + j) + 1 := by omega
    rw [h1]
    change kempeL E1 E2 x0 (k + j) ∪ _ = _
    rw [ih]
    exact h

private lemma kempeL_fixpoint {m n : ℕ} (E1 E2 : Finset (Fin m × Fin n)) (x0 : Fin m) :
    kempeL E1 E2 x0 (m + 1) = kempeL E1 E2 x0 m := by
  by_contra hne
  have hstrict : ∀ k ≤ m, (kempeL E1 E2 x0 k).card < (kempeL E1 E2 x0 (k + 1)).card := by
    intro k hkm
    have hsub := kempeL_mono E1 E2 x0 k
    have hne_k : kempeL E1 E2 x0 k ≠ kempeL E1 E2 x0 (k + 1) := by
      intro heq
      have hfix := kempeL_eq_succ_of_eq E1 E2 x0 k heq.symm (m + 1 - k)
      have hfix2 := kempeL_eq_succ_of_eq E1 E2 x0 k heq.symm (m - k)
      have ha : k + (m + 1 - k) = m + 1 := by omega
      have hb : k + (m - k) = m := by omega
      rw [ha] at hfix
      rw [hb] at hfix2
      exact hne (hfix.trans hfix2.symm)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_k⟩)
  have hge : ∀ k ≤ m + 1, k + 1 ≤ (kempeL E1 E2 x0 k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [kempeL, Finset.card_singleton, le_refl]
    | succ k ih =>
      intro hkm
      have h1 := ih (by omega)
      have h2 := hstrict k (by omega)
      omega
  have hm1 := hge (m + 1) le_rfl
  have hle : (kempeL E1 E2 x0 (m + 1)).card ≤ m := by
    calc
      (kempeL E1 E2 x0 (m + 1)).card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  omega

private lemma kempeL_origin {m n : ℕ} (E1 E2 : Finset (Fin m × Fin n)) (x0 : Fin m) :
    ∀ k : ℕ, ∀ x ∈ kempeL E1 E2 x0 k,
      x = x0 ∨ ∃ y ∈ (E1.filter (fun e => e.1 ∈ kempeL E1 E2 x0 k)).image Prod.snd, (x, y) ∈ E2 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact Or.inl (Finset.mem_singleton.mp hx)
  | succ k ih =>
    intro x hx
    have hsub : kempeL E1 E2 x0 k ⊆ kempeL E1 E2 x0 (k + 1) := kempeL_mono E1 E2 x0 k
    have hRsub : (E1.filter (fun e => e.1 ∈ kempeL E1 E2 x0 k)).image Prod.snd ⊆
        (E1.filter (fun e => e.1 ∈ kempeL E1 E2 x0 (k + 1))).image Prod.snd := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
      have he' := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he'.1, hsub he'.2⟩, rfl⟩
    dsimp only [kempeL] at hx
    rcases Finset.mem_union.mp hx with hprev | hnew
    · rcases ih x hprev with rfl | ⟨y, hy, hxy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, hRsub hy, hxy⟩
    · rcases Finset.mem_image.mp hnew with ⟨e, he, rfl⟩
      have he' := Finset.mem_filter.mp he
      exact Or.inr ⟨e.2, hRsub he'.2, by simpa using he'.1⟩

private lemma kempe_component {m n : ℕ} (E1 E2 : Finset (Fin m × Fin n))
    (hM1 : IsMatching E1) (hM2 : IsMatching E2) (hdisj : Disjoint E1 E2)
    (x0 : Fin m) (hx0 : ∀ y, (x0, y) ∉ E2) :
    let SL := kempeL E1 E2 x0 m
    let SR := (E1.filter (fun e => e.1 ∈ SL)).image Prod.snd
    let W := (E1 ∪ E2).filter (fun e => e.1 ∈ SL)
    x0 ∈ SL ∧
    (∀ e ∈ E1 ∪ E2, e.1 ∈ SL ↔ e.2 ∈ SR) ∧
    (∀ y ∈ SR, ∃ x ∈ SL, (x, y) ∈ E1) ∧
    (W ∩ E1).card = SR.card ∧
    (W ∩ E2).card + 1 = SL.card ∧
    ((W ∩ E1).card = (W ∩ E2).card ∨ (W ∩ E1).card = (W ∩ E2).card + 1) := by
  classical
  set SL := kempeL E1 E2 x0 m
  set SR := (E1.filter (fun e => e.1 ∈ SL)).image Prod.snd
  set W := (E1 ∪ E2).filter (fun e => e.1 ∈ SL)
  have hx0_SL : x0 ∈ SL := kempeL_mono_le E1 E2 x0 0 m (Nat.zero_le m) (Finset.mem_singleton_self x0)
  have hiff : ∀ e ∈ E1 ∪ E2, e.1 ∈ SL ↔ e.2 ∈ SR := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · constructor
      · intro h1
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he1, h1⟩, rfl⟩
      · intro h2
        rcases Finset.mem_image.mp h2 with ⟨g, hg, hge⟩
        have hg' := Finset.mem_filter.mp hg
        have heq : g = e := hM1 g hg'.1 e he1 (Or.inr hge)
        rw [← heq]
        exact hg'.2
    · constructor
      · intro h1
        rcases kempeL_origin E1 E2 x0 m e.1 h1 with hx0eq | ⟨y, hy, hxy⟩
        · exfalso
          apply hx0 e.2
          rw [← hx0eq]
          exact he2
        · have heq : (e.1, y) = e := hM2 (e.1, y) hxy e he2 (Or.inl rfl)
          have hy_eq : y = e.2 := congrArg Prod.snd heq
          rwa [← hy_eq]
      · intro h2
        have hmem_succ : e.1 ∈ kempeL E1 E2 x0 (m + 1) := by
          dsimp only [kempeL]
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he2, h2⟩, rfl⟩
        rw [kempeL_fixpoint] at hmem_succ
        exact hmem_succ
  have hSR_mem : ∀ y ∈ SR, ∃ x ∈ SL, (x, y) ∈ E1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    have he' := Finset.mem_filter.mp he
    exact ⟨e.1, he'.2, he'.1⟩
  have hWE1_eq : W ∩ E1 = E1.filter (fun e => e.1 ∈ SL) := by
    ext e
    simp only [W, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]
    tauto
  have hWE2_eq : W ∩ E2 = E2.filter (fun e => e.1 ∈ SL) := by
    ext e
    simp only [W, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]
    tauto
  have hcard1 : (W ∩ E1).card = SR.card := by
    rw [hWE1_eq]
    symm
    apply Finset.card_image_of_injOn
    intro e1 h1 e2 h2 heq
    exact hM1 e1 (Finset.mem_filter.mp h1).1 e2 (Finset.mem_filter.mp h2).1 (Or.inr heq)
  have hWE2_img_fst : (W ∩ E2).image Prod.fst = SL.erase x0 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, hWE2_eq, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨he2, heSL⟩, rfl⟩
      refine ⟨?_, heSL⟩
      intro heq
      apply hx0 e.2
      rw [← heq]
      exact he2
    · rintro ⟨hne, hxSL⟩
      rcases kempeL_origin E1 E2 x0 m x hxSL with h | ⟨y, _, hxy⟩
      · exact (hne h).elim
      · exact ⟨(x, y), ⟨hxy, hxSL⟩, rfl⟩
  have hcard2 : (W ∩ E2).card + 1 = SL.card := by
    have h1 : (SL.erase x0).card = (W ∩ E2).card := by
      rw [← hWE2_img_fst]
      exact Finset.card_image_of_injOn fun e1 h1 e2 h2 heq =>
        hM2 e1 (Finset.mem_inter.mp h1).2 e2 (Finset.mem_inter.mp h2).2 (Or.inl heq)
    have h2 : (SL.erase x0).card = SL.card - 1 := Finset.card_erase_of_mem hx0_SL
    have hpos : 0 < SL.card := Finset.card_pos.mpr ⟨x0, hx0_SL⟩
    omega
  have hSR_le_SL : SR.card ≤ SL.card := by
    rw [← hcard1]
    have hsub : (W ∩ E1).image Prod.fst ⊆ SL := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rw [hWE1_eq] at he
      exact (Finset.mem_filter.mp he).2
    have himg : ((W ∩ E1).image Prod.fst).card = (W ∩ E1).card :=
      Finset.card_image_of_injOn fun e1 h1 e2 h2 heq =>
        hM1 e1 (Finset.mem_inter.mp h1).2 e2 (Finset.mem_inter.mp h2).2 (Or.inl heq)
    rw [← himg]
    exact Finset.card_le_card hsub
  have hWE2_le_SR : (W ∩ E2).card ≤ SR.card := by
    have hsub : (W ∩ E2).image Prod.snd ⊆ SR := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
      rw [hWE2_eq] at he
      have he' := Finset.mem_filter.mp he
      exact (hiff e (Finset.mem_union_right _ he'.1)).mp he'.2
    have himg : ((W ∩ E2).image Prod.snd).card = (W ∩ E2).card :=
      Finset.card_image_of_injOn fun e1 h1 e2 h2 heq =>
        hM2 e1 (Finset.mem_inter.mp h1).2 e2 (Finset.mem_inter.mp h2).2 (Or.inr heq)
    rw [← himg]
    exact Finset.card_le_card hsub
  have _ := hdisj
  have hor : (W ∩ E1).card = (W ∩ E2).card ∨ (W ∩ E1).card = (W ∩ E2).card + 1 := by omega
  exact ⟨hx0_SL, hiff, hSR_mem, hcard1, hcard2, hor⟩

private lemma flip_proper {m n b : ℕ} (E : Finset (Fin m × Fin n)) (f : Fin m × Fin n → Fin b)
    (hf : Proper E f) (c1 c2 : Fin b) (hc : c1 ≠ c2)
    (W : Finset (Fin m × Fin n))
    (hW_sub : W ⊆ E.filter (fun e => f e = c1 ∨ f e = c2))
    (hW_closed : ∀ e ∈ E.filter (fun e => f e = c1 ∨ f e = c2),
      ∀ g ∈ E.filter (fun e => f e = c1 ∨ f e = c2),
      (e.1 = g.1 ∨ e.2 = g.2) → (e ∈ W ↔ g ∈ W)) :
    Proper E (fun e => if e ∈ W then (if f e = c1 then c2 else c1) else f e) := by
  classical
  let f' : Fin m × Fin n → Fin b := fun e =>
    if e ∈ W then (if f e = c1 then c2 else c1) else f e
  intro e heE g hgE hfg htouch
  change f' e = f' g at hfg
  have hmem_pair : ∀ x ∈ E, (f' x = c1 ∨ f' x = c2) ↔ (f x = c1 ∨ f x = c2) := by
    intro x hxE
    by_cases hxW : x ∈ W
    · have hx12 : f x = c1 ∨ f x = c2 := (Finset.mem_filter.mp (hW_sub hxW)).2
      by_cases hx1 : f x = c1
      · simp only [f', hxW, hx1, ↓reduceIte, or_true, true_or]
      · simp only [f', hxW, hx1, ↓reduceIte, true_or, true_iff, false_or]
        exact hx12.resolve_left hx1
    · simp only [f', hxW, ↓reduceIte]
  by_cases h12 : f' e = c1 ∨ f' e = c2
  · have he12 : e ∈ E.filter (fun x => f x = c1 ∨ f x = c2) :=
      Finset.mem_filter.mpr ⟨heE, (hmem_pair e heE).mp h12⟩
    have hg12 : g ∈ E.filter (fun x => f x = c1 ∨ f x = c2) :=
      Finset.mem_filter.mpr ⟨hgE, (hmem_pair g hgE).mp (hfg ▸ h12)⟩
    have hWiff : e ∈ W ↔ g ∈ W := hW_closed e he12 g hg12 htouch
    by_cases heW : e ∈ W
    · have hgW : g ∈ W := hWiff.mp heW
      have he_c : f e = c1 ∨ f e = c2 := (Finset.mem_filter.mp he12).2
      have hg_c : f g = c1 ∨ f g = c2 := (Finset.mem_filter.mp hg12).2
      have hfeg : f e = f g := by
        rcases he_c with h1 | h2 <;> rcases hg_c with g1 | g2
        · rw [h1, g1]
        · have hg1 : f g ≠ c1 := fun h => hc (h.symm.trans g2)
          simp only [f', heW, hgW, h1, hg1, ↓reduceIte] at hfg
          exact (hc hfg.symm).elim
        · have he1 : f e ≠ c1 := fun h => hc (h.symm.trans h2)
          simp only [f', heW, hgW, he1, g1, ↓reduceIte] at hfg
          exact (hc hfg).elim
        · rw [h2, g2]
      exact hf e heE g hgE hfeg htouch
    · have hgW : g ∉ W := fun h => heW (hWiff.mpr h)
      simp only [f', heW, hgW, ↓reduceIte] at hfg
      exact hf e heE g hgE hfg htouch
  · have heW : e ∉ W := by
      intro h
      have := (hmem_pair e heE).mpr (Finset.mem_filter.mp (hW_sub h)).2
      exact h12 this
    have hgW : g ∉ W := by
      intro h
      have := (hmem_pair g hgE).mpr (Finset.mem_filter.mp (hW_sub h)).2
      rw [← hfg] at this
      exact h12 this
    simp only [f', heW, hgW, ↓reduceIte] at hfg
    exact hf e heE g hgE hfg htouch

private lemma konig_coloring {m n b : ℕ} (hb : 0 < b) :
    ∀ k : ℕ, ∀ E : Finset (Fin m × Fin n),
      E.card = k →
      (∀ i : Fin m, (E.filter fun e => e.1 = i).card ≤ b) →
      (∀ j : Fin n, (E.filter fun e => e.2 = j).card ≤ b) →
      ∃ f : Fin m × Fin n → Fin b, Proper E f := by
  classical
  intro k
  induction k with
  | zero =>
    intro E hcard _ _
    have hE0 : E = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨fun _ => ⟨0, hb⟩, ?_⟩
    intro e he
    rw [hE0] at he
    exact (Finset.notMem_empty e he).elim
  | succ k ih =>
    intro E hcard hdegL hdegR
    have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e0, he0E⟩ := hEne
    set E' := E.erase e0
    have hcard' : E'.card = k := by
      rw [Finset.card_erase_of_mem he0E, hcard]
      omega
    have hdegL' : ∀ i : Fin m, (E'.filter fun e => e.1 = i).card ≤ b := fun i =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset e0 E))) (hdegL i)
    have hdegR' : ∀ j : Fin n, (E'.filter fun e => e.2 = j).card ≤ b := fun j =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset e0 E))) (hdegR j)
    obtain ⟨f, hf⟩ := ih E' hcard' hdegL' hdegR'
    have hltL : (E'.filter fun e => e.1 = e0.1).card < b := by
      have hsub : E'.filter (fun e => e.1 = e0.1) ⊆ (E.filter fun e => e.1 = e0.1).erase e0 := by
        intro e he
        have he' := Finset.mem_filter.mp he
        have hne := (Finset.mem_erase.mp he'.1).1
        have heE := (Finset.mem_erase.mp he'.1).2
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨heE, he'.2⟩⟩
      have he0L : e0 ∈ E.filter (fun e => e.1 = e0.1) := Finset.mem_filter.mpr ⟨he0E, rfl⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem he0L
      have h3 := hdegL e0.1
      have hpos : 0 < (E.filter fun e => e.1 = e0.1).card := Finset.card_pos.mpr ⟨e0, he0L⟩
      omega
    have hltR : (E'.filter fun e => e.2 = e0.2).card < b := by
      have hsub : E'.filter (fun e => e.2 = e0.2) ⊆ (E.filter fun e => e.2 = e0.2).erase e0 := by
        intro e he
        have he' := Finset.mem_filter.mp he
        have hne := (Finset.mem_erase.mp he'.1).1
        have heE := (Finset.mem_erase.mp he'.1).2
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨heE, he'.2⟩⟩
      have he0R : e0 ∈ E.filter (fun e => e.2 = e0.2) := Finset.mem_filter.mpr ⟨he0E, rfl⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem he0R
      have h3 := hdegR e0.2
      have hpos : 0 < (E.filter fun e => e.2 = e0.2).card := Finset.card_pos.mpr ⟨e0, he0R⟩
      omega
    have hmissL : ∃ c2 : Fin b, ∀ e ∈ E', e.1 = e0.1 → f e ≠ c2 := by
      set used := (E'.filter fun e => e.1 = e0.1).image f
      have hcard_lt : used.card < (Finset.univ : Finset (Fin b)).card := by
        calc
          used.card ≤ (E'.filter fun e => e.1 = e0.1).card := Finset.card_image_le
          _ < b := hltL
          _ = (Finset.univ : Finset (Fin b)).card := (Fintype.card_fin b).symm
      have hne : ((Finset.univ : Finset (Fin b)) \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have hsub : (Finset.univ : Finset (Fin b)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp h0
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨c2, hc2⟩ := hne
      refine ⟨c2, fun e heE' he1 heq => ?_⟩
      have hmem : c2 ∈ used := Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE', he1⟩, heq⟩
      exact (Finset.mem_sdiff.mp hc2).2 hmem
    have hmissR : ∃ c1 : Fin b, ∀ e ∈ E', e.2 = e0.2 → f e ≠ c1 := by
      set used := (E'.filter fun e => e.2 = e0.2).image f
      have hcard_lt : used.card < (Finset.univ : Finset (Fin b)).card := by
        calc
          used.card ≤ (E'.filter fun e => e.2 = e0.2).card := Finset.card_image_le
          _ < b := hltR
          _ = (Finset.univ : Finset (Fin b)).card := (Fintype.card_fin b).symm
      have hne : ((Finset.univ : Finset (Fin b)) \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have hsub : (Finset.univ : Finset (Fin b)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp h0
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨c1, hc1⟩ := hne
      refine ⟨c1, fun e heE' he2 heq => ?_⟩
      have hmem : c1 ∈ used := Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE', he2⟩, heq⟩
      exact (Finset.mem_sdiff.mp hc1).2 hmem
    obtain ⟨c2, hc2⟩ := hmissL
    obtain ⟨c1, hc1⟩ := hmissR
    by_cases hceq : c1 = c2
    · subst hceq
      let f' : Fin m × Fin n → Fin b := fun e => if e = e0 then c1 else f e
      refine ⟨f', ?_⟩
      intro e heE g hgE hfg htouch
      by_cases hee0 : e = e0
      · subst hee0
        by_cases hge0 : g = e
        · exact hge0.symm
        · have hgE' : g ∈ E' := Finset.mem_erase.mpr ⟨hge0, hgE⟩
          simp only [f', ↓reduceIte, hge0] at hfg
          rcases htouch with h1 | h2
          · exact (hc2 g hgE' h1.symm hfg.symm).elim
          · exact (hc1 g hgE' h2.symm hfg.symm).elim
      · by_cases hge0 : g = e0
        · subst hge0
          have heE' : e ∈ E' := Finset.mem_erase.mpr ⟨hee0, heE⟩
          simp only [f', ↓reduceIte, hee0] at hfg
          rcases htouch with h1 | h2
          · exact (hc2 e heE' h1 hfg).elim
          · exact (hc1 e heE' h2 hfg).elim
        · have heE' : e ∈ E' := Finset.mem_erase.mpr ⟨hee0, heE⟩
          have hgE' : g ∈ E' := Finset.mem_erase.mpr ⟨hge0, hgE⟩
          simp only [f', hee0, hge0, ↓reduceIte] at hfg
          exact hf e heE' g hgE' hfg htouch
    · set E1 := E'.filter (fun e => f e = c1)
      set E2 := E'.filter (fun e => f e = c2)
      have hM1 : IsMatching E1 := fun e he g hg ht =>
        hf e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1
          ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hg).2.symm) ht
      have hM2 : IsMatching E2 := fun e he g hg ht =>
        hf e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1
          ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hg).2.symm) ht
      have hdisj : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hceq ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hx0 : ∀ y, (e0.1, y) ∉ E2 := fun y hy =>
        hc2 (e0.1, y) (Finset.mem_filter.mp hy).1 rfl (Finset.mem_filter.mp hy).2
      have hkc := kempe_component E1 E2 hM1 hM2 hdisj e0.1 hx0
      set SL := kempeL E1 E2 e0.1 m
      set SR := (E1.filter (fun e => e.1 ∈ SL)).image Prod.snd
      set W := (E1 ∪ E2).filter (fun e => e.1 ∈ SL)
      have hE12 : E1 ∪ E2 = E'.filter (fun e => f e = c1 ∨ f e = c2) := by
        ext e; simp only [E1, E2, Finset.mem_union, Finset.mem_filter]; tauto
      have hW_sub : W ⊆ E'.filter (fun e => f e = c1 ∨ f e = c2) := by
        rw [← hE12]; exact Finset.filter_subset _ _
      have hW_closed : ∀ e ∈ E'.filter (fun e => f e = c1 ∨ f e = c2),
          ∀ g ∈ E'.filter (fun e => f e = c1 ∨ f e = c2),
          (e.1 = g.1 ∨ e.2 = g.2) → (e ∈ W ↔ g ∈ W) := by
        intro e he g hg ht
        rw [← hE12] at he hg
        simp only [W, Finset.mem_filter, he, hg, true_and]
        rcases ht with h1 | h2
        · rw [h1]
        · rw [hkc.2.1 e he, hkc.2.1 g hg, h2]
      let f1 : Fin m × Fin n → Fin b :=
        fun e => if e ∈ W then (if f e = c1 then c2 else c1) else f e
      have hf1_prop : Proper E' f1 := flip_proper E' f hf c1 c2 hceq W hW_sub hW_closed
      have hf1_missL : ∀ e ∈ E', e.1 = e0.1 → f1 e ≠ c1 := by
        intro e heE' he1 heq
        by_cases heW : e ∈ W
        · have he12 : f e = c1 ∨ f e = c2 := (Finset.mem_filter.mp (hW_sub heW)).2
          rcases he12 with h1 | h2
          · simp only [f1, heW, h1, ↓reduceIte] at heq
            exact hceq heq.symm
          · exact hc2 e heE' he1 h2
        · simp only [f1, heW, ↓reduceIte] at heq
          have he1_mem : e ∈ E1 := Finset.mem_filter.mpr ⟨heE', heq⟩
          have heW_mem : e ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ he1_mem, he1 ▸ hkc.1⟩
          exact heW heW_mem
      have hf1_missR : ∀ e ∈ E', e.2 = e0.2 → f1 e ≠ c1 := by
        intro e heE' he2 heq
        have hy0_not_SR : e0.2 ∉ SR := by
          intro hSR
          obtain ⟨x, _, hxE1⟩ := hkc.2.2.1 e0.2 hSR
          exact hc1 (x, e0.2) (Finset.mem_filter.mp hxE1).1 rfl (Finset.mem_filter.mp hxE1).2
        by_cases heW : e ∈ W
        · have he12 : e ∈ E1 ∪ E2 := (Finset.mem_filter.mp heW).1
          have heSL : e.1 ∈ SL := (Finset.mem_filter.mp heW).2
          have heSR : e.2 ∈ SR := (hkc.2.1 e he12).mp heSL
          rw [he2] at heSR
          exact hy0_not_SR heSR
        · simp only [f1, heW, ↓reduceIte] at heq
          exact hc1 e heE' he2 heq
      let f2 : Fin m × Fin n → Fin b := fun e => if e = e0 then c1 else f1 e
      refine ⟨f2, ?_⟩
      intro e heE g hgE hfg htouch
      by_cases hee0 : e = e0
      · subst hee0
        by_cases hge0 : g = e
        · exact hge0.symm
        · have hgE' : g ∈ E' := Finset.mem_erase.mpr ⟨hge0, hgE⟩
          simp only [f2, ↓reduceIte, hge0] at hfg
          rcases htouch with h1 | h2
          · exact (hf1_missL g hgE' h1.symm hfg.symm).elim
          · exact (hf1_missR g hgE' h2.symm hfg.symm).elim
      · by_cases hge0 : g = e0
        · subst hge0
          have heE' : e ∈ E' := Finset.mem_erase.mpr ⟨hee0, heE⟩
          simp only [f2, ↓reduceIte, hee0] at hfg
          rcases htouch with h1 | h2
          · exact (hf1_missL e heE' h1 hfg).elim
          · exact (hf1_missR e heE' h2 hfg).elim
        · have heE' : e ∈ E' := Finset.mem_erase.mpr ⟨hee0, heE⟩
          have hgE' : g ∈ E' := Finset.mem_erase.mpr ⟨hge0, hgE⟩
          simp only [f2, hee0, hge0, ↓reduceIte] at hfg
          exact hf1_prop e heE' g hgE' hfg htouch

private lemma exists_imbalanced_component {m n : ℕ} :
    ∀ s : ℕ, ∀ E1 E2 : Finset (Fin m × Fin n),
      E1.card + E2.card = s →
      IsMatching E1 → IsMatching E2 → Disjoint E1 E2 →
      E2.card < E1.card →
      ∃ W ⊆ E1 ∪ E2,
        (∀ e ∈ E1 ∪ E2, ∀ g ∈ E1 ∪ E2, (e.1 = g.1 ∨ e.2 = g.2) → (e ∈ W ↔ g ∈ W)) ∧
        (W ∩ E1).card = (W ∩ E2).card + 1 := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro E1 E2 hs hM1 hM2 hdisj hlt
    set L1 := E1.image Prod.fst
    set L2 := E2.image Prod.fst
    have hL1 : L1.card = E1.card := Finset.card_image_of_injOn fun e1 h1 e2 h2 heq =>
      hM1 e1 h1 e2 h2 (Or.inl heq)
    have hL2 : L2.card = E2.card := Finset.card_image_of_injOn fun e1 h1 e2 h2 heq =>
      hM2 e1 h1 e2 h2 (Or.inl heq)
    have hne : (L1 \ L2).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0)
      omega
    obtain ⟨x0, hx0⟩ := hne
    have hx0_L1 : x0 ∈ L1 := (Finset.mem_sdiff.mp hx0).1
    have hx0_nL2 : x0 ∉ L2 := (Finset.mem_sdiff.mp hx0).2
    have hx0_E2 : ∀ y, (x0, y) ∉ E2 := fun y hy =>
      hx0_nL2 (Finset.mem_image.mpr ⟨(x0, y), hy, rfl⟩)
    have hkc := kempe_component E1 E2 hM1 hM2 hdisj x0 hx0_E2
    set SL := kempeL E1 E2 x0 m
    set W := (E1 ∪ E2).filter (fun e => e.1 ∈ SL)
    have hW_sub : W ⊆ E1 ∪ E2 := Finset.filter_subset _ _
    have hW_closed : ∀ e ∈ E1 ∪ E2, ∀ g ∈ E1 ∪ E2, (e.1 = g.1 ∨ e.2 = g.2) → (e ∈ W ↔ g ∈ W) := by
      intro e he g hg ht
      simp only [W, Finset.mem_filter, he, hg, true_and]
      rcases ht with h1 | h2
      · rw [h1]
      · rw [hkc.2.1 e he, hkc.2.1 g hg, h2]
    rcases hkc.2.2.2.2.2 with heq | hgood
    · change (W ∩ E1).card = (W ∩ E2).card at heq
      set E1' := E1 \ W
      set E2' := E2 \ W
      have hWE1_pos : 0 < (W ∩ E1).card := by
        rcases Finset.mem_image.mp hx0_L1 with ⟨e, he1, hefst⟩
        refine Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨?_, he1⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ he1, hefst.symm ▸ hkc.1⟩
      have hcard1' : E1'.card + (W ∩ E1).card = E1.card := by
        have h1 : E1'.card = E1.card - (W ∩ E1).card := Finset.card_sdiff
        have h3 : (W ∩ E1).card ≤ E1.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hcard2' : E2'.card + (W ∩ E2).card = E2.card := by
        have h1 : E2'.card = E2.card - (W ∩ E2).card := Finset.card_sdiff
        have h3 : (W ∩ E2).card ≤ E2.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hM1' : IsMatching E1' := fun e he g hg ht =>
        hM1 e (Finset.mem_sdiff.mp he).1 g (Finset.mem_sdiff.mp hg).1 ht
      have hM2' : IsMatching E2' := fun e he g hg ht =>
        hM2 e (Finset.mem_sdiff.mp he).1 g (Finset.mem_sdiff.mp hg).1 ht
      have hdisj' : Disjoint E1' E2' := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
      obtain ⟨W', hW'sub, hW'closed, hW'good⟩ :=
        ih (E1'.card + E2'.card) (by omega) E1' E2' rfl hM1' hM2' hdisj' (by omega)
      have hE12'_eq : E1' ∪ E2' = (E1 ∪ E2) \ W := by
        ext e; simp only [E1', E2', Finset.mem_union, Finset.mem_sdiff]; tauto
      have hW'_sub_all : W' ⊆ E1 ∪ E2 :=
        Finset.Subset.trans hW'sub (by rw [hE12'_eq]; exact Finset.sdiff_subset)
      have hW'_disj_W : Disjoint W' W := by
        rw [Finset.disjoint_left]
        intro e heW' heW
        have he' := hW'sub heW'
        rw [hE12'_eq] at he'
        exact (Finset.mem_sdiff.mp he').2 heW
      refine ⟨W', hW'_sub_all, ?_, ?_⟩
      · intro e he g hg ht
        by_cases heW : e ∈ W
        · have hgW : g ∈ W := (hW_closed e he g hg ht).mp heW
          have he_n : e ∉ W' := fun h => Finset.disjoint_left.mp hW'_disj_W h heW
          have hg_n : g ∉ W' := fun h => Finset.disjoint_left.mp hW'_disj_W h hgW
          tauto
        · have hgW : g ∉ W := fun h => heW ((hW_closed e he g hg ht).mpr h)
          have he' : e ∈ E1' ∪ E2' := by rw [hE12'_eq]; exact Finset.mem_sdiff.mpr ⟨he, heW⟩
          have hg' : g ∈ E1' ∪ E2' := by rw [hE12'_eq]; exact Finset.mem_sdiff.mpr ⟨hg, hgW⟩
          exact hW'closed e he' g hg' ht
      · have hI1 : W' ∩ E1' = W' ∩ E1 := by
          ext e
          simp only [E1', Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun hW => Finset.disjoint_left.mp hW'_disj_W h1 hW⟩
        have hI2 : W' ∩ E2' = W' ∩ E2 := by
          ext e
          simp only [E2', Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun hW => Finset.disjoint_left.mp hW'_disj_W h1 hW⟩
        rw [← hI1, ← hI2]
        exact hW'good
    · exact ⟨W, hW_sub, hW_closed, hgood⟩

private lemma balance_coloring {m n b : ℕ} (E : Finset (Fin m × Fin n)) :
    ∀ phi : ℕ, ∀ f : Fin m × Fin n → Fin b,
      Proper E f →
      (∑ c : Fin b, (E.filter fun e => f e = c).card ^ 2) = phi →
      ∃ g : Fin m × Fin n → Fin b, Proper E g ∧
        ∀ i j : Fin b, (E.filter fun e => g e = i).card ≤ (E.filter fun e => g e = j).card + 1 := by
  classical
  intro phi
  induction phi using Nat.strong_induction_on with
  | ind phi ih =>
    intro f hf hphi
    by_cases hbal : ∀ i j : Fin b, (E.filter fun e => f e = i).card ≤ (E.filter fun e => f e = j).card + 1
    · exact ⟨f, hf, hbal⟩
    · push Not at hbal
      obtain ⟨c1, c2, hgap⟩ := hbal
      have hc : c1 ≠ c2 := fun h => by rw [h] at hgap; omega
      set E1 := E.filter (fun e => f e = c1)
      set E2 := E.filter (fun e => f e = c2)
      have hM1 : IsMatching E1 := fun e he g hg ht =>
        hf e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1
          ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hg).2.symm) ht
      have hM2 : IsMatching E2 := fun e he g hg ht =>
        hf e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1
          ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hg).2.symm) ht
      have hdisj : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hc ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      obtain ⟨W, hW_sub, hW_closed, hW_good⟩ :=
        exists_imbalanced_component (E1.card + E2.card) E1 E2 rfl hM1 hM2 hdisj (by omega)
      have hE12 : E1 ∪ E2 = E.filter (fun e => f e = c1 ∨ f e = c2) := by
        ext e; simp only [E1, E2, Finset.mem_union, Finset.mem_filter]; tauto
      let f' : Fin m × Fin n → Fin b :=
        fun e => if e ∈ W then (if f e = c1 then c2 else c1) else f e
      have hf' : Proper E f' :=
        flip_proper E f hf c1 c2 hc W (hE12 ▸ hW_sub) (hE12 ▸ hW_closed)
      have hcard_other : ∀ c : Fin b, c ≠ c1 → c ≠ c2 →
          (E.filter fun e => f' e = c).card = (E.filter fun e => f e = c).card := by
        intro c hc1 hc2
        congr 1
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨heE, hfe'⟩
          have heW : e ∉ W := by
            intro h
            by_cases h1 : f e = c1
            · simp only [f', h, h1, ↓reduceIte] at hfe'; exact hc2 hfe'.symm
            · simp only [f', h, h1, ↓reduceIte] at hfe'; exact hc1 hfe'.symm
          simp only [f', heW, ↓reduceIte] at hfe'
          exact ⟨heE, hfe'⟩
        · rintro ⟨heE, hfe⟩
          have heW : e ∉ W := by
            intro h
            rcases Finset.mem_union.mp (hW_sub h) with h1 | h2
            · exact hc1 (hfe.symm.trans (Finset.mem_filter.mp h1).2)
            · exact hc2 (hfe.symm.trans (Finset.mem_filter.mp h2).2)
          exact ⟨heE, by simp only [f', heW, ↓reduceIte]; exact hfe⟩
      have hset1' : E.filter (fun e => f' e = c1) = (E1 \ W) ∪ (W ∩ E2) := by
        ext e
        simp only [E1, E2, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        by_cases heW : e ∈ W
        · have he12 := Finset.mem_union.mp (hW_sub heW)
          simp only [E1, E2, Finset.mem_filter] at he12
          by_cases h1 : f e = c1
          · constructor
            · rintro ⟨_, hfe'⟩
              simp only [f', heW, h1, ↓reduceIte] at hfe'
              exact (hc hfe'.symm).elim
            · rintro (⟨_, hnw⟩ | ⟨_, _, h2⟩)
              · exact (hnw heW).elim
              · exact (hc (h1.symm.trans h2)).elim
          · rcases he12 with ⟨_, h1'⟩ | ⟨heE, h2⟩
            · exact (h1 h1').elim
            · constructor
              · intro _; exact Or.inr ⟨heW, heE, h2⟩
              · intro _; exact ⟨heE, by simp only [f', heW, h1, ↓reduceIte]⟩
        · simp only [f', heW, ↓reduceIte, not_false_eq_true, and_true, false_and, or_false]
      have hset2' : E.filter (fun e => f' e = c2) = (E2 \ W) ∪ (W ∩ E1) := by
        ext e
        simp only [E1, E2, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        by_cases heW : e ∈ W
        · have he12 := Finset.mem_union.mp (hW_sub heW)
          simp only [E1, E2, Finset.mem_filter] at he12
          by_cases h1 : f e = c1
          · rcases he12 with ⟨heE, _⟩ | ⟨_, h2⟩
            · constructor
              · intro _; exact Or.inr ⟨heW, heE, h1⟩
              · intro _; exact ⟨heE, by simp only [f', heW, h1, ↓reduceIte]⟩
            · exact (hc (h1.symm.trans h2)).elim
          · constructor
            · rintro ⟨_, hfe'⟩
              simp only [f', heW, h1, ↓reduceIte] at hfe'
              exact (hc hfe').elim
            · rintro (⟨_, hnw⟩ | ⟨_, _, h1'⟩)
              · exact (hnw heW).elim
              · exact (h1 h1').elim
        · simp only [f', heW, ↓reduceIte, not_false_eq_true, and_true, false_and, or_false]
      have hdisj1' : Disjoint (E1 \ W) (W ∩ E2) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hdisj2' : Disjoint (E2 \ W) (W ∩ E1) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hcard1' : (E.filter fun e => f' e = c1).card + 1 = E1.card := by
        rw [hset1', Finset.card_union_of_disjoint hdisj1', Finset.card_sdiff]
        have hle : (W ∩ E1).card ≤ E1.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hcard2' : (E.filter fun e => f' e = c2).card = E2.card + 1 := by
        rw [hset2', Finset.card_union_of_disjoint hdisj2', Finset.card_sdiff]
        have hle : (W ∩ E2).card ≤ E2.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hphi_lt : (∑ c : Fin b, (E.filter fun e => f' e = c).card ^ 2) < phi := by
        rw [← hphi]
        have hc1_mem : c1 ∈ (Finset.univ : Finset (Fin b)) := Finset.mem_univ c1
        have hc2_mem : c2 ∈ (Finset.univ : Finset (Fin b)).erase c1 :=
          Finset.mem_erase.mpr ⟨hc.symm, Finset.mem_univ c2⟩
        rw [← Finset.add_sum_erase _ _ hc1_mem, ← Finset.add_sum_erase _ _ hc2_mem,
            ← Finset.add_sum_erase _ _ hc1_mem, ← Finset.add_sum_erase _ _ hc2_mem]
        have hrest :
            (∑ c ∈ ((Finset.univ : Finset (Fin b)).erase c1).erase c2,
              (E.filter fun e => f' e = c).card ^ 2) =
            ∑ c ∈ ((Finset.univ : Finset (Fin b)).erase c1).erase c2,
              (E.filter fun e => f e = c).card ^ 2 := by
          apply Finset.sum_congr rfl
          intro c hc_er
          have hnc2 := (Finset.mem_erase.mp hc_er).1
          have hnc1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1
          rw [hcard_other c hnc1 hnc2]
        rw [hrest]
        set a1 := (E.filter fun e => f' e = c1).card
        set a2 := E2.card
        have hE1_eq : E1.card = a1 + 1 := by omega
        have hsq_lt : a1 ^ 2 + (a2 + 1) ^ 2 < (a1 + 1) ^ 2 + a2 ^ 2 := by
          have ha2_lt : a2 < a1 := by omega
          set d := a1 - a2
          have hsub : a1 = a2 + d := (Nat.add_sub_of_le (le_of_lt ha2_lt)).symm
          have hd : 0 < d := by omega
          rw [hsub]
          have h1 : (a2 + d + 1) ^ 2 + a2 ^ 2 = (a2 + d) ^ 2 + (a2 + 1) ^ 2 + 2 * d := by ring
          omega
        rw [hcard2']
        change a1 ^ 2 + ((a2 + 1) ^ 2 + _) < E1.card ^ 2 + (a2 ^ 2 + _)
        rw [hE1_eq]
        omega
      exact ih _ hphi_lt f' hf' rfl

theorem Conjectures.Goldbach.Hpz63aLayers : (by
  classical
  exact
    ∀ (m n b : ℕ) (E : Finset (Fin m × Fin n)), 0 < b →
      (∀ i : Fin m, (E.filter fun e => e.1 = i).card ≤ b) →
      (∀ j : Fin n, (E.filter fun e => e.2 = j).card ≤ b) →
      ∃ f : Fin m × Fin n → Fin b,
        (∀ e ∈ E, ∀ g ∈ E, f e = f g → e.1 = g.1 ∨ e.2 = g.2 → e = g) ∧
        (∀ i j : Fin b, (E.filter fun e => f e = i).card ≤ (E.filter fun e => f e = j).card + 1)) := by
  classical
  intro m n b E hb hdegL hdegR
  obtain ⟨f0, hf0⟩ := konig_coloring hb E.card E rfl hdegL hdegR
  exact balance_coloring E _ f0 hf0 rfl
