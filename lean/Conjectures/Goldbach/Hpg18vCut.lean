import Mathlib

open Finset

namespace HpgCut2

lemma fiber_card_eq {α : Type*} [DecidableEq α] (B C : Finset α) (f : α → ℕ)
    (h : ∀ i : ℕ, (C.filter (fun x => f x = i)).card = (B.filter (fun x => f x = i)).card)
    (I : Finset ℕ) :
    (C.filter (fun x => f x ∈ I)).card = (B.filter (fun x => f x ∈ I)).card := by
  have hsum : ∀ (s : Finset α),
      (s.filter (fun x => f x ∈ I)).card = ∑ i ∈ I, (s.filter (fun x => f x = i)).card := by
    intro s
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := s.filter (fun x => f x ∈ I)) (t := I)
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, hri⟩, hxi⟩
      exact ⟨hx, hxi⟩
    · rintro ⟨hx, hxi⟩
      exact ⟨⟨hx, by rw [hxi]; exact hi⟩, hxi⟩
  rw [hsum C, hsum B]
  exact Finset.sum_congr rfl fun i _ => h i

lemma cut_dir_one (S A B : Finset ℕ) (hA : A ⊆ S) (hB : B ⊆ S) (r c : ℕ → ℕ) :
    ∀ C : Finset ℕ, C ⊆ S → Disjoint A C →
      (∀ i : ℕ, (C.filter (fun x => r x = i)).card = (B.filter (fun x => r x = i)).card) →
      (∀ j : ℕ, (C.filter (fun x => c x = j)).card = (B.filter (fun x => c x = j)).card) →
      ∀ I J : Finset ℕ,
        (B.filter (fun x => r x ∈ I)).card ≤
          (B.filter (fun x => c x ∈ J)).card +
          ((S \ A).filter (fun x => r x ∈ I ∧ c x ∉ J)).card := by
  intro C hCsub hdisj hr hc I J
  rw [← fiber_card_eq B C r hr I]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := C.filter (fun x => r x ∈ I)) (p := fun x => c x ∈ J)
  have hpart : (C.filter (fun x => r x ∈ I)).card =
      (C.filter (fun x => r x ∈ I ∧ c x ∈ J)).card +
      (C.filter (fun x => r x ∈ I ∧ c x ∉ J)).card := by
    rw [← hsplit]
    simp only [Finset.filter_filter]
  have hsub1 : (C.filter (fun x => r x ∈ I ∧ c x ∈ J)).card ≤
      (C.filter (fun x => c x ∈ J)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  have hsub2 : (C.filter (fun x => r x ∈ I ∧ c x ∉ J)).card ≤
      ((S \ A).filter (fun x => r x ∈ I ∧ c x ∉ J)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_sdiff.mpr ⟨hCsub hx.1, ?_⟩, hx.2⟩
    intro hxA
    exact Finset.disjoint_left.mp hdisj hxA hx.1
  have hcol : (C.filter (fun x => c x ∈ J)).card = (B.filter (fun x => c x ∈ J)).card :=
    fiber_card_eq B C c hc J
  calc (C.filter (fun x => r x ∈ I)).card
      = (C.filter (fun x => r x ∈ I ∧ c x ∈ J)).card +
        (C.filter (fun x => r x ∈ I ∧ c x ∉ J)).card := hpart
    _ ≤ (C.filter (fun x => c x ∈ J)).card +
        ((S \ A).filter (fun x => r x ∈ I ∧ c x ∉ J)).card := add_le_add hsub1 hsub2
    _ = (B.filter (fun x => c x ∈ J)).card +
        ((S \ A).filter (fun x => r x ∈ I ∧ c x ∉ J)).card := by rw [hcol]

lemma card_filter_subtype {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    ((Finset.univ : Finset ↥s).filter (fun x => p x.1)).card = (s.filter p).card := by
  classical
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩
  · intro a _ a' _ h
    exact Subtype.ext h
  · intro b hb
    refine ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩

lemma card_filter_image_val {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : Function.Injective f) (p : ℕ → Prop) [DecidablePred p] :
    ((s.image f).filter p).card = (s.filter (fun a => p (f a))).card := by
  classical
  rw [← Finset.card_image_of_injective (s.filter (fun a => p (f a))) hf]
  congr 1
  ext y
  constructor
  · intro hy
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp hy).2⟩, rfl⟩
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩, (Finset.mem_filter.mp ha).2⟩

def cutRel (B E : Finset ℕ) (r c : ℕ → ℕ) : (↥B ⊕ ↥E) → (↥B ⊕ ↥E) → Prop
  | Sum.inl b, Sum.inr e => r e.1 = r b.1
  | Sum.inr e, Sum.inr e' => e.1 = e'.1
  | Sum.inr e, Sum.inl b => c e.1 = c b.1
  | Sum.inl _, Sum.inl _ => False

lemma hall_condition (B E : Finset ℕ) (r c : ℕ → ℕ) [DecidableRel (cutRel B E r c)]
    (hcut : ∀ I J : Finset ℕ,
      (B.filter (fun x => r x ∈ I)).card ≤
        (B.filter (fun x => c x ∈ J)).card +
        (E.filter (fun x => r x ∈ I ∧ c x ∉ J)).card) :
    ∀ W : Finset (↥B ⊕ ↥E),
      W.card ≤ #{x | ∃ a ∈ W, cutRel B E r c a x} := by
  classical
  intro W
  let I : Finset ℕ := W.biUnion (fun a : ↥B ⊕ ↥E => match a with
    | Sum.inl b => {r b.1}
    | Sum.inr _ => ∅)
  let Ep : Finset ↥E := Finset.univ.filter (fun e => (Sum.inr e : ↥B ⊕ ↥E) ∈ W)
  let J : Finset ℕ := Ep.image (fun e => c e.1)
  let Brow : Finset ↥B := Finset.univ.filter (fun b => (Sum.inl b : ↥B ⊕ ↥E) ∈ W)
  let E0 : Finset ↥E := Finset.univ.filter (fun e => r e.1 ∈ I ∧ c e.1 ∉ J)
  let E1 : Finset ↥E := Finset.univ.filter (fun e => r e.1 ∈ I ∨ e ∈ Ep)
  let BJ : Finset ↥B := Finset.univ.filter (fun b => c b.1 ∈ J)
  let N1 : Finset (↥B ⊕ ↥E) := E1.image (fun e => (Sum.inr e : ↥B ⊕ ↥E))
  let N2 : Finset (↥B ⊕ ↥E) := BJ.image (fun b => (Sum.inl b : ↥B ⊕ ↥E))
  let N : Finset (↥B ⊕ ↥E) := Finset.univ.filter (fun x => ∃ a ∈ W, cutRel B E r c a x)
  have hI_mem : ∀ b : ↥B, (Sum.inl b : ↥B ⊕ ↥E) ∈ W → r b.1 ∈ I := by
    intro b hb
    change r b.1 ∈ W.biUnion (fun a : ↥B ⊕ ↥E => match a with
      | Sum.inl b => {r b.1}
      | Sum.inr _ => ∅)
    exact Finset.mem_biUnion.mpr ⟨Sum.inl b, hb, by simp⟩
  have hEp_mem : ∀ e : ↥E, e ∈ Ep ↔ (Sum.inr e : ↥B ⊕ ↥E) ∈ W := by
    intro e
    simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and]
  have hBrow_mem : ∀ b : ↥B, b ∈ Brow ↔ (Sum.inl b : ↥B ⊕ ↥E) ∈ W := by
    intro b
    dsimp only [Brow]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrow : Brow.card ≤ (B.filter (fun x => r x ∈ I)).card := by
    refine Finset.card_le_card_of_injOn (fun b : ↥B => b.1) ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨b.2, hI_mem b (Finset.mem_filter.mp hb).2⟩
    · intro b _ b' _ h
      exact Subtype.ext h
  have hW_eq : W = Brow.image (fun b => (Sum.inl b : ↥B ⊕ ↥E)) ∪
      Ep.image (fun e => (Sum.inr e : ↥B ⊕ ↥E)) := by
    ext a
    cases a with
    | inl b =>
      rw [Finset.mem_union]
      constructor
      · intro h
        exact Or.inl (Finset.mem_image.mpr ⟨b, (hBrow_mem b).mpr h, rfl⟩)
      · intro h
        rcases h with h | h
        · rcases Finset.mem_image.mp h with ⟨b', hb', hbeq⟩
          have hb_eq : b' = b := Sum.inl.inj hbeq
          rw [hb_eq] at hb'
          exact (hBrow_mem b).mp hb'
        · rcases Finset.mem_image.mp h with ⟨e, _, heq⟩
          exact absurd heq Sum.inr_ne_inl
    | inr e =>
      rw [Finset.mem_union]
      constructor
      · intro h
        exact Or.inr (Finset.mem_image.mpr ⟨e, (hEp_mem e).mpr h, rfl⟩)
      · intro h
        rcases h with h | h
        · rcases Finset.mem_image.mp h with ⟨b, _, heq⟩
          exact absurd heq Sum.inl_ne_inr
        · rcases Finset.mem_image.mp h with ⟨e', he', heq⟩
          have he_eq : e' = e := Sum.inr.inj heq
          rw [he_eq] at he'
          exact (hEp_mem e).mp he'
  have hdisj : Disjoint (Brow.image (fun b => (Sum.inl b : ↥B ⊕ ↥E)))
      (Ep.image (fun e => (Sum.inr e : ↥B ⊕ ↥E))) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨e, _, h⟩
    exact Sum.inr_ne_inl h
  have hW_card : W.card = Brow.card + Ep.card := by
    rw [hW_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h),
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj h)]
  have hN1 : N1 ⊆ N := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    dsimp only [N]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp he).2 with hrI | hep
    · dsimp only [I] at hrI
      rw [Finset.mem_biUnion] at hrI
      rcases hrI with ⟨a, haW, haI⟩
      cases a with
      | inl b =>
        have hreq : r e.1 = r b.1 := by simpa using haI
        exact ⟨Sum.inl b, haW, hreq⟩
      | inr e' => simp at haI
    · exact ⟨Sum.inr e, (hEp_mem e).mp hep, rfl⟩
  have hN2 : N2 ⊆ N := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    dsimp only [N]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcJ : c b.1 ∈ J := (Finset.mem_filter.mp hb).2
    dsimp only [J] at hcJ
    rw [Finset.mem_image] at hcJ
    rcases hcJ with ⟨e, hep, hce⟩
    exact ⟨Sum.inr e, (hEp_mem e).mp hep, hce⟩
  have hN12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
    exact Sum.inr_ne_inl h.symm
  have hN_card : N1.card + N2.card ≤ N.card := by
    rw [← Finset.card_union_of_disjoint hN12]
    exact Finset.card_le_card (Finset.union_subset hN1 hN2)
  have hN1card : N1.card = E1.card :=
    Finset.card_image_of_injective E1 (fun _ _ h => Sum.inr.inj h)
  have hN2card : N2.card = BJ.card :=
    Finset.card_image_of_injective BJ (fun _ _ h => Sum.inl.inj h)
  have hE0_sub : E0 ⊆ E1 := by
    intro e he
    simp only [E0, E1, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact Or.inl he.1
  have hEp_sub : Ep ⊆ E1 := by
    intro e he
    simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr he
  have hE0_disj : Disjoint E0 Ep := by
    rw [Finset.disjoint_left]
    intro e he0 hep
    have h0 := (Finset.mem_filter.mp he0).2
    have hJc : c e.1 ∈ J := by
      dsimp only [J]
      rw [Finset.mem_image]
      exact ⟨e, hep, rfl⟩
    exact h0.2 hJc
  have hE_ineq : Ep.card + E0.card ≤ E1.card := by
    rw [add_comm]
    rw [← Finset.card_union_of_disjoint hE0_disj]
    exact Finset.card_le_card (Finset.union_subset hE0_sub hEp_sub)
  have hE0card : E0.card = (E.filter (fun x => r x ∈ I ∧ c x ∉ J)).card :=
    card_filter_subtype E (fun x => r x ∈ I ∧ c x ∉ J)
  have hBJcard : BJ.card = (B.filter (fun x => c x ∈ J)).card :=
    card_filter_subtype B (fun x => c x ∈ J)
  have hbound : (B.filter (fun x => r x ∈ I)).card + Ep.card ≤ N1.card + N2.card := by
    have h1 := hcut I J
    rw [hN1card, hN2card]
    omega
  show W.card ≤ N.card
  calc W.card = Brow.card + Ep.card := hW_card
    _ ≤ (B.filter (fun x => r x ∈ I)).card + Ep.card := Nat.add_le_add_right hrow _
    _ ≤ N1.card + N2.card := hbound
    _ ≤ N.card := hN_card

end HpgCut2

theorem Conjectures.Goldbach.Hpg18vCut : (by
  classical
  exact
    ∀ S A B : Finset ℕ, A ⊆ S → B ⊆ S → ∀ r c : ℕ → ℕ,
    let good := fun C : Finset ℕ => C ⊆ S ∧
      (∀ i : ℕ, (C.filter (fun x => r x = i)).card = (B.filter (fun x => r x = i)).card) ∧
      (∀ j : ℕ, (C.filter (fun x => c x = j)).card = (B.filter (fun x => c x = j)).card)
    ((∃ C : Finset ℕ, good C ∧ Disjoint A C) ↔
      ∀ I J : Finset ℕ,
        (B.filter (fun x => r x ∈ I)).card ≤
          (B.filter (fun x => c x ∈ J)).card +
          ((S \ A).filter (fun x => r x ∈ I ∧ c x ∉ J)).card)) := by
  classical
  intro S A B hA hB r c
  dsimp only
  constructor
  · rintro ⟨C, hgood, hdisj⟩
    rcases hgood with ⟨hCsub, hr, hc⟩
    intro I J
    exact HpgCut2.cut_dir_one S A B hA hB r c C hCsub hdisj hr hc I J
  · intro hcut
    let E := S \ A
    have hcutE : ∀ I J : Finset ℕ,
        (B.filter (fun x => r x ∈ I)).card ≤
          (B.filter (fun x => c x ∈ J)).card +
          (E.filter (fun x => r x ∈ I ∧ c x ∉ J)).card := by
      intro I J
      exact hcut I J
    obtain ⟨f, hf_inj, hf_rel⟩ :=
      (Fintype.all_card_le_filter_rel_iff_exists_injective (HpgCut2.cutRel B E r c)).mp
        (HpgCut2.hall_condition B E r c hcutE)
    have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
    have hf_inl : ∀ b : ↥B, ∃ e : ↥E, f (Sum.inl b) = Sum.inr e := by
      intro b
      cases h : f (Sum.inl b) with
      | inl b' =>
        have hr := hf_rel (Sum.inl b)
        rw [h] at hr
        exact absurd hr (by simp [HpgCut2.cutRel])
      | inr e => exact ⟨e, rfl⟩
    let g : ↥B → ↥E := fun b => Classical.choose (hf_inl b)
    have hg : ∀ b : ↥B, f (Sum.inl b) = Sum.inr (g b) := fun b => Classical.choose_spec (hf_inl b)
    have hg_row : ∀ b : ↥B, r (g b).1 = r b.1 := by
      intro b
      have h := hf_rel (Sum.inl b)
      rw [hg b] at h
      exact h
    let Csub : Finset ↥E := Finset.univ.filter (fun e => ∃ b : ↥B, f (Sum.inl b) = Sum.inr e)
    let C : Finset ℕ := Csub.image (fun e => e.1)
    have hrow_count : ∀ i : ℕ,
        (C.filter (fun x => r x = i)).card = (B.filter (fun x => r x = i)).card := by
      intro i
      dsimp only [C]
      rw [HpgCut2.card_filter_image_val Csub (fun e => e.1) (fun _ _ h => Subtype.ext h)
        (fun x => r x = i)]
      rw [← HpgCut2.card_filter_subtype B (fun x => r x = i)]
      symm
      refine Finset.card_bij (fun b _ => g b) ?_ ?_ ?_
      · intro b hb
        have hbi : r b.1 = i := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, hg b⟩⟩
        · rw [hg_row b, hbi]
      · intro b _ b' _ h
        apply Sum.inl.inj
        have h1 : f (Sum.inl b) = f (Sum.inl b') := by rw [hg b, hg b', h]
        exact hf_inj h1
      · intro e he
        have he' := Finset.mem_filter.mp he
        have heC : e ∈ Csub := he'.1
        have hri : r e.1 = i := he'.2
        rcases (Finset.mem_filter.mp heC).2 with ⟨b, hb⟩
        have hgb : g b = e := by
          have h1 : (Sum.inr (g b) : ↥B ⊕ ↥E) = Sum.inr e := by rw [← hg b, hb]
          exact Sum.inr.inj h1
        refine ⟨b, ?_, hgb⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hg_row b, hgb, hri]
    have hcol_ex : ∀ b : ↥B, ∃ e : ↥E, f (Sum.inr e) = Sum.inl b ∧ e ∈ Csub := by
      intro b
      obtain ⟨a, ha⟩ := hf_surj (Sum.inl b)
      cases a with
      | inl b' =>
        have hr := hf_rel (Sum.inl b')
        rw [ha] at hr
        exact absurd hr (by simp [HpgCut2.cutRel])
      | inr e =>
        refine ⟨e, ha, ?_⟩
        obtain ⟨a', ha'⟩ := hf_surj (Sum.inr e)
        cases a' with
        | inl b0 => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b0, ha'⟩⟩
        | inr e' =>
          have hr := hf_rel (Sum.inr e')
          rw [ha'] at hr
          have heq : e' = e := Subtype.ext hr
          rw [heq] at ha'
          rw [ha] at ha'
          exact False.elim (Sum.inl_ne_inr ha')
    let h : ↥B → ↥E := fun b => Classical.choose (hcol_ex b)
    have hh : ∀ b : ↥B, f (Sum.inr (h b)) = Sum.inl b :=
      fun b => (Classical.choose_spec (hcol_ex b)).1
    have hhC : ∀ b : ↥B, h b ∈ Csub :=
      fun b => (Classical.choose_spec (hcol_ex b)).2
    have hcol_count : ∀ j : ℕ,
        (C.filter (fun x => c x = j)).card = (B.filter (fun x => c x = j)).card := by
      intro j
      dsimp only [C]
      rw [HpgCut2.card_filter_image_val Csub (fun e => e.1) (fun _ _ h => Subtype.ext h)
        (fun x => c x = j)]
      rw [← HpgCut2.card_filter_subtype B (fun x => c x = j)]
      symm
      refine Finset.card_bij (fun b _ => h b) ?_ ?_ ?_
      · intro b hb
        have hbj : c b.1 = j := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact hhC b
        · have hrel := hf_rel (Sum.inr (h b))
          rw [hh b] at hrel
          rw [hrel, hbj]
      · intro b _ b' _ hb_eq
        have h1 : (Sum.inl b : ↥B ⊕ ↥E) = Sum.inl b' := by
          rw [← hh b, ← hh b', hb_eq]
        exact Sum.inl.inj h1
      · intro e he
        have he' := Finset.mem_filter.mp he
        have heC : e ∈ Csub := he'.1
        have hcj : c e.1 = j := he'.2
        rcases (Finset.mem_filter.mp heC).2 with ⟨b0, hb0⟩
        have hfe : ∃ b : ↥B, f (Sum.inr e) = Sum.inl b := by
          cases hfe' : f (Sum.inr e) with
          | inl b => exact ⟨b, rfl⟩
          | inr e' =>
            have hr := hf_rel (Sum.inr e)
            rw [hfe'] at hr
            have heq : e = e' := Subtype.ext hr
            have hinj : (Sum.inl b0 : ↥B ⊕ ↥E) = Sum.inr e :=
              hf_inj (by rw [hb0, hfe', ← heq])
            exact False.elim (Sum.inl_ne_inr hinj)
        rcases hfe with ⟨b, hb⟩
        have hhb : h b = e := by
          apply Sum.inr.inj
          apply hf_inj
          rw [hh b, hb]
        refine ⟨b, ?_, hhb⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hrel := hf_rel (Sum.inr e)
        rw [hb] at hrel
        rw [← hrel, hcj]
    have hCE : ∀ x : ℕ, x ∈ C → x ∈ S \ A := by
      intro x hx
      dsimp only [C] at hx
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact e.2
    have hCsubS : C ⊆ S := by
      intro x hx
      exact (Finset.mem_sdiff.mp (hCE x hx)).1
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hxA hxC
      exact (Finset.mem_sdiff.mp (hCE x hxC)).2 hxA
    exact ⟨C, ⟨hCsubS, hrow_count, hcol_count⟩, hdisj⟩
