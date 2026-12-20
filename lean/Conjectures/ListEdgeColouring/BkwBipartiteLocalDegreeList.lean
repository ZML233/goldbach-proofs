import Mathlib
import Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList.GalvinMultigraph.Local.Main

theorem Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    (Loop → ∀ (S : SetE) (L : Lists),
      Bip S →
      (∀ e ∈ S, ∀ u v, ends e = s(u, v) → max ((Star S u).card) ((Star S v).card) ≤ (L e).card) →
      Sol S L)) := by
  classical
  intro V E _ ends
  dsimp only
  intro hLoop S L hBip hdeg
  -- choose unordered-pair representatives
  let z : E → V × V := fun e => Quot.out (ends e)
  have hz : ∀ e, Sym2.mk (z e).1 (z e).2 = ends e := by
    intro e
    change Quot.mk (Sym2.Rel V) (Quot.out (ends e)) = ends e
    exact Quot.out_eq (ends e)
  obtain ⟨p, hp⟩ := hBip
  -- orient each edge from its p-true endpoint to its p-false endpoint
  let left0 : E → V := fun e => if p (z e).1 = true then (z e).1 else (z e).2
  let right0 : E → V := fun e => if p (z e).1 = true then (z e).2 else (z e).1
  have hp_neq : ∀ e ∈ S, p (z e).1 ≠ p (z e).2 := by
    intro e he
    have m1 : (z e).1 ∈ ends e := by rw [← hz e]; exact Sym2.mem_mk_left _ _
    have m2 : (z e).2 ∈ ends e := by rw [← hz e]; exact Sym2.mem_mk_right _ _
    have hne : (z e).1 ≠ (z e).2 := by
      intro h
      apply hLoop e
      rw [← hz e, h]
      simp
    exact hp e he (z e).1 m1 (z e).2 m2 hne
  have hpair : ∀ e ∈ S, Sym2.mk (left0 e) (right0 e) = ends e := by
    intro e he
    have hn := hp_neq e he
    cases ha : p (z e).1 <;> cases hb : p (z e).2
    · exact absurd (ha.trans hb.symm) hn
    · simp [left0, right0, ha, hb]
      rw [Sym2.eq_swap]
      exact hz e
    · simp [left0, right0, ha, hb, hz e]
    · exact absurd (ha.trans hb.symm) hn
  have hlt : ∀ e ∈ S, p (left0 e) = true := by
    intro e he
    have hn := hp_neq e he
    cases ha : p (z e).1 <;> cases hb : p (z e).2 <;> simp_all [left0]
  have hrt : ∀ e ∈ S, p (right0 e) = false := by
    intro e he
    have hn := hp_neq e he
    cases ha : p (z e).1 <;> cases hb : p (z e).2 <;> simp_all [right0]
  let Es := {e : E // e ∈ S}
  let A := {u : V // ∃ e : Es, left0 e.1 = u}
  let B := {u : V // ∃ e : Es, right0 e.1 = u}
  haveI : Fintype A := Fintype.ofSurjective (fun e : Es => (⟨left0 e.1, ⟨e, rfl⟩⟩ : A))
    (by rintro ⟨u, e, rfl⟩; exact ⟨e, rfl⟩)
  haveI : Fintype B := Fintype.ofSurjective (fun e : Es => (⟨right0 e.1, ⟨e, rfl⟩⟩ : B))
    (by rintro ⟨u, e, rfl⟩; exact ⟨e, rfl⟩)
  let left : Es → A := fun e => ⟨left0 e.1, ⟨e, rfl⟩⟩
  let right : Es → B := fun e => ⟨right0 e.1, ⟨e, rfl⟩⟩
  have hLup : ∀ e : Es, max (GalvinMultigraph.Local.degL left (left e))
      (GalvinMultigraph.Local.degR right (right e)) ≤ (L e.1).card := by
    intro e
    have hmemL : ∀ f : Es, left f = left e ↔ left0 f.1 = left0 e.1 := by
      intro f; constructor <;> intro h
      · exact congrArg Subtype.val h
      · exact Subtype.ext h
    have hmemR : ∀ f : Es, right f = right e ↔ right0 f.1 = right0 e.1 := by
      intro f; constructor <;> intro h
      · exact congrArg Subtype.val h
      · exact Subtype.ext h
    have hcardL : GalvinMultigraph.Local.degL left (left e) =
        (S.filter (fun f => left0 f = left0 e.1)).card := by
      unfold GalvinMultigraph.Local.degL
      -- count subtypes vs original elements
      let g : Es → E := Subtype.val
      have hinj : Function.Injective (fun f : Es => f.1) := Subtype.val_injective
      have hset : ((Finset.univ.filter fun f : Es => left f = left e).image (fun f : Es => f.1)) =
          S.filter (fun f => left0 f = left0 e.1) := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨_, hfe⟩
          exact Finset.mem_filter.mpr ⟨f.2, (hmemL f).mp hfe⟩
        · intro hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hxe⟩
          exact Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemL ⟨x,hxS⟩).mpr hxe⟩, rfl⟩
      calc (Finset.univ.filter fun f : Es => left f = left e).card
          = ((Finset.univ.filter fun f : Es => left f = left e).image (fun f : Es => f.1)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ = (S.filter fun f => left0 f = left0 e.1).card := by rw [hset]
    have hcardR : GalvinMultigraph.Local.degR right (right e) =
        (S.filter (fun f => right0 f = right0 e.1)).card := by
      unfold GalvinMultigraph.Local.degR
      have hinj : Function.Injective (fun f : Es => f.1) := Subtype.val_injective
      have hset : ((Finset.univ.filter fun f : Es => right f = right e).image (fun f : Es => f.1)) =
          S.filter (fun f => right0 f = right0 e.1) := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
          rcases Finset.mem_filter.mp hf with ⟨_, hfe⟩
          exact Finset.mem_filter.mpr ⟨f.2, (hmemR f).mp hfe⟩
        · intro hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hxe⟩
          exact Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemR ⟨x,hxS⟩).mpr hxe⟩, rfl⟩
      calc (Finset.univ.filter fun f : Es => right f = right e).card
          = ((Finset.univ.filter fun f : Es => right f = right e).image (fun f : Es => f.1)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ = (S.filter fun f => right0 f = right0 e.1).card := by rw [hset]
    have hStarL : (S.filter (fun f => left0 f = left0 e.1)) = S.filter (fun f => left0 e.1 ∈ ends f) := by
      ext f; constructor
      · intro hf
        rcases Finset.mem_filter.mp hf with ⟨hfS, hfe⟩
        exact Finset.mem_filter.mpr ⟨hfS, by rw [← hpair f hfS, hfe]; exact Sym2.mem_mk_left _ _⟩
      · intro hf
        rcases Finset.mem_filter.mp hf with ⟨hfS, hfe⟩
        rw [← hpair f hfS] at hfe
        simp only [Sym2.mem_iff] at hfe
        rcases hfe with h1 | h2
        · exact Finset.mem_filter.mpr ⟨hfS, h1.symm⟩
        · exfalso
          have hc : p (left0 e.1) = p (right0 f) := by rw [h2]
          rw [hlt e.1 e.2, hrt f hfS] at hc
          exact Bool.noConfusion hc
    have hStarR : (S.filter (fun f => right0 f = right0 e.1)) = S.filter (fun f => right0 e.1 ∈ ends f) := by
      ext f; constructor
      · intro hf
        rcases Finset.mem_filter.mp hf with ⟨hfS, hfe⟩
        exact Finset.mem_filter.mpr ⟨hfS, by rw [← hpair f hfS, hfe]; exact Sym2.mem_mk_right _ _⟩
      · intro hf
        rcases Finset.mem_filter.mp hf with ⟨hfS, hfe⟩
        rw [← hpair f hfS] at hfe
        simp only [Sym2.mem_iff] at hfe
        rcases hfe with h1 | h2
        · exfalso
          have hc : p (right0 e.1) = p (left0 f) := by rw [h1]
          rw [hrt e.1 e.2, hlt f hfS] at hc
          exact Bool.noConfusion hc
        · exact Finset.mem_filter.mpr ⟨hfS, h2.symm⟩
    have h := hdeg e.1 e.2 (left0 e.1) (right0 e.1) (hpair e.1 e.2).symm
    rw [hcardL, hcardR, hStarL, hStarR]
    exact h
  obtain ⟨φ, hφmem, hφproper⟩ :=
    GalvinMultigraph.Local.galvin_bkw_local left right (fun e : Es => L e.1) hLup
  -- extend the colouring from S to all edges
  have hleft_mem_true : ∀ g (hg : g ∈ S) v, v ∈ ends g → p v = true → left0 g = v := by
    intro g hg v hv hpv
    have hm : v ∈ Sym2.mk (left0 g) (right0 g) := by
      rw [hpair g hg]
      exact hv
    rw [Sym2.mem_iff] at hm
    rcases hm with h | h
    · exact h.symm
    · have hc : p v = false := by rw [h]; exact hrt g hg
      rw [hpv] at hc
      exact Bool.noConfusion hc
  have hright_mem_false : ∀ g (hg : g ∈ S) v, v ∈ ends g → p v = false → right0 g = v := by
    intro g hg v hv hpv
    have hm : v ∈ Sym2.mk (left0 g) (right0 g) := by
      rw [hpair g hg]
      exact hv
    rw [Sym2.mem_iff] at hm
    rcases hm with h | h
    · have hc : p v = true := by rw [h]; exact hlt g hg
      rw [hpv] at hc
      exact Bool.noConfusion hc
    · exact h.symm
  let c : E → ℕ := fun e => if h : e ∈ S then φ ⟨e, h⟩ else 0
  refine ⟨c, ?_, ?_⟩
  · intro e he f hf hadj
    rcases hadj with ⟨hne, v, hve, hvf⟩
    have hvp : p v = true ∨ p v = false := by cases p v <;> simp
    rcases hvp with hpv | hpv
    · have heqA : left (⟨e, he⟩ : Es) = left ⟨f, hf⟩ := by
        apply Subtype.ext
        change left0 e = left0 f
        exact (hleft_mem_true e he v hve hpv).trans (hleft_mem_true f hf v hvf hpv).symm
      have hneEF : (⟨e, he⟩ : Es) ≠ ⟨f, hf⟩ := by
        intro h; exact hne (congrArg Subtype.val h)
      have hproper := hφproper ⟨e, he⟩ ⟨f, hf⟩ hneEF (Or.inl heqA)
      simpa only [c, dif_pos he, dif_pos hf] using hproper
    · have heqB : right (⟨e, he⟩ : Es) = right ⟨f, hf⟩ := by
        apply Subtype.ext
        change right0 e = right0 f
        exact (hright_mem_false e he v hve hpv).trans (hright_mem_false f hf v hvf hpv).symm
      have hneEF : (⟨e, he⟩ : Es) ≠ ⟨f, hf⟩ := by
        intro h; exact hne (congrArg Subtype.val h)
      have hproper := hφproper ⟨e, he⟩ ⟨f, hf⟩ hneEF (Or.inr heqB)
      simpa only [c, dif_pos he, dif_pos hf] using hproper
  · intro e he
    simp only [c, dif_pos he]
    exact hφmem ⟨e, he⟩
