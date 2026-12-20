import Mathlib
import Conjectures.Vizing.ClusterRectangleProjectionBound
import Conjectures.Vizing.MinimumDominationBlockReplacement
import Conjectures.Vizing.SplitGraphIndependentTarget

theorem Conjectures.Vizing.ClusterTargetAndSplitElimination : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      (g h : ℕ) (D : Finset (V × W)),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let noP3 : Finset V → Prop := fun U =>
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c
    minD H Finset.univ h → cov (G.boxProd H) D Finset.univ →
    (∀ U : Finset V, noP3 U → minD G U g → g * h ≤ D.card) ∧
    (∀ (C I : Finset V), Nonempty V → Disjoint C I → C ∪ I = Finset.univ →
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) →
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      minD G Finset.univ g →
      (∃ U : Finset V, noP3 U ∧ minD G U g) ∧ g * h ≤ D.card)) := by
  classical
  intro V W _ _ G H g h D
  dsimp only
  intro hH hD
  have hPart1 : ∀ U : Finset V,
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c) →
      IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
        ∀ v ∈ U, ∃ u ∈ S, u = v ∨ G.Adj u v} g →
      g * h ≤ D.card := by
    intro U hnoP3 hGU
    -- The relation equal-or-adjacent is an equivalence relation on U.
    let r : U → U → Prop := fun x y => x = y ∨ G.Adj x.1 y.1
    have hrrefl : ∀ x : U, r x x := fun x => Or.inl rfl
    have hrsymm : ∀ {x y : U}, r x y → r y x := by
      intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hrtrans : ∀ {x y z : U}, r x y → r y z → r x z := by
      intro x y z hxy hyz
      rcases hxy with hxy | hxy
      · subst x
        exact hyz
      rcases hyz with hyz | hyz
      · subst z
        exact Or.inr hxy
      by_cases hxz : x.1 = z.1
      · exact Or.inl (Subtype.ext hxz)
      · exact Or.inr (hnoP3 x.1 x.2 y.1 y.2 z.1 z.2 hxy hyz hxz)
    let sU : Setoid U :=
      { r := r
        iseqv := ⟨hrrefl, hrsymm, hrtrans⟩ }
    let qtype := Quotient sU
    let cls : qtype → Finset V := fun q =>
      Finset.univ.filter (fun x => ∃ hx : x ∈ U, Quotient.mk sU ⟨x, hx⟩ = q)
    let c : ℕ := Fintype.card qtype
    let e : qtype ≃ Fin c := Fintype.equivFin qtype
    let C : Fin c → Finset V := fun i => cls (e.symm i)
    have memC : ∀ (i : Fin c) (x : V), x ∈ C i ↔
        ∃ hx : x ∈ U, Quotient.mk sU ⟨x, hx⟩ = e.symm i := by
      intro i x
      simp only [C, cls, Finset.mem_filter, Finset.mem_univ, true_and]
    have hrep : ∀ q : qtype, ∃ x : U, Quotient.mk sU x = q := by
      intro q
      induction q using Quotient.inductionOn with
      | h x => exact ⟨x, rfl⟩
    have hCne : ∀ i : Fin c, (C i).Nonempty := by
      intro i
      obtain ⟨x, hx⟩ := hrep (e.symm i)
      exact ⟨x.1, (memC i x.1).mpr ⟨x.2, hx⟩⟩
    have hCclique : ∀ i : Fin c, (C i).Nonempty ∧
        ∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → G.Adj u v := by
      intro i
      refine ⟨hCne i, ?_⟩
      intro u hu v hv huv
      rcases (memC i u).mp hu with ⟨huU, hqu⟩
      rcases (memC i v).mp hv with ⟨hvU, hqv⟩
      have hq : Quotient.mk sU ⟨u, huU⟩ = Quotient.mk sU ⟨v, hvU⟩ := hqu.trans hqv.symm
      have hr : r ⟨u, huU⟩ ⟨v, hvU⟩ := Quotient.exact hq
      rcases hr with heq | hadj
      · exact (huv (congrArg Subtype.val heq)).elim
      · exact hadj
    have hCdistinct : ∀ i j : Fin c, i ≠ j → Disjoint (C i) (C j) ∧
        ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v := by
      intro i j hij
      constructor
      · rw [Finset.disjoint_left]
        intro x hxi hxj
        rcases (memC i x).mp hxi with ⟨hxu, hqi⟩
        rcases (memC j x).mp hxj with ⟨hxu', hqj⟩
        have heq : e.symm i = e.symm j := hqi.symm.trans hqj
        exact hij (e.symm.injective heq)
      · intro u hu v hv hadj
        rcases (memC i u).mp hu with ⟨huU, hqu⟩
        rcases (memC j v).mp hv with ⟨hvU, hqv⟩
        have hr : r ⟨u, huU⟩ ⟨v, hvU⟩ := Or.inr hadj
        have hq : Quotient.mk sU ⟨u, huU⟩ = Quotient.mk sU ⟨v, hvU⟩ := Quotient.sound hr
        have heq : e.symm i = e.symm j := hqu.symm.trans (hq.trans hqv)
        exact hij (e.symm.injective heq)
    have hUnion : Finset.univ.biUnion C = U := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hi⟩
        exact ((memC i x).mp hi).choose
      · intro hxU
        let q : qtype := Quotient.mk sU ⟨x, hxU⟩
        let i : Fin c := e q
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
        refine (memC i x).mpr ⟨hxU, ?_⟩
        change Quotient.mk sU ⟨x, hxU⟩ = e.symm (e (Quotient.mk sU ⟨x, hxU⟩))
        rw [Equiv.symm_apply_apply]
    -- Choose a minimum dominating set of H, and split it into closed-neighborhood blocks.
    obtain ⟨Q, hQcard, hQcov⟩ := hH.1
    have hQmin : IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧
        ∀ v ∈ (Finset.univ : Finset W), ∃ u ∈ S, u = v ∨ H.Adj u v} Q.card := by
      rw [hQcard]
      exact hH
    obtain ⟨π, hπblocks⟩ :=
      (Conjectures.Vizing.MinimumDominationBlockReplacement W H Finset.univ Q hQcov hQmin).1
    have hcoverP : ∀ v ∈ U ×ˢ (Finset.univ : Finset W),
        ∃ u ∈ D, u = v ∨ (G.boxProd H).Adj u v := by
      intro v hv
      exact hD v (Finset.mem_univ v)
    have hcl := Conjectures.Vizing.ClusterRectangleProjectionBound V W G H c C U
      Finset.univ Q π D g h hUnion hCclique hCdistinct hGU hQcov hH hQcard hπblocks hcoverP
    exact hcl.1.trans hcl.2
  constructor
  · exact hPart1
  · intro C I hne hdisj hunion hCcl hIind hGuniv
    obtain ⟨U, hUind, hUmin⟩ :=
      (Conjectures.Vizing.SplitGraphIndependentTarget).1 V G C I g hne hdisj hunion hCcl hIind hGuniv
    have hnoP3 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by
      intro a ha b hb c hc hab hbc hne'
      exact (hUind b hb c hc hbc).elim
    exact ⟨⟨U, hnoP3, hUmin⟩, hPart1 U hnoP3 hUmin⟩
