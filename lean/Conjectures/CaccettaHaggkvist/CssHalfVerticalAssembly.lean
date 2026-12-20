import Mathlib
import Conjectures.CaccettaHaggkvist.CssTwoCliquesHalfBound
import Conjectures.CaccettaHaggkvist.CssCircularIntervalHalfBound
import Conjectures.CaccettaHaggkvist.CssStrongConnAndDegreeFloor
import Conjectures.CaccettaHaggkvist.CssFourFreeHalfBound
import Conjectures.CaccettaHaggkvist.CssKostochkaNondegreeThree
import Conjectures.CaccettaHaggkvist.CssOrderTenFloor

theorem Conjectures.CaccettaHaggkvist.CssHalfVerticalAssembly : (by
  classical
  let CssCore : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
        ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
      let NonEdges : Rel → ℕ := fun A =>
        (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
      let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
      let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F =>
        F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let In : Rel → V → Finset V := fun A v => Finset.univ.filter (fun u => A u v)
      let NonDeg : Rel → V → ℕ := fun A v =>
        (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card
      let StrongConn : Rel → Prop := fun A =>
        ∀ u v : V, u = v ∨ ∃ m, 0 < m ∧ Walk A m u v
      let IsClique : Rel → Finset V → Prop := fun A K =>
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
      let TwoCliques : Rel → Prop := fun A =>
        ∃ K1 K2 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ ∀ v : V, v ∈ K1 ∨ v ∈ K2
      let CircOrder : ℕ → ℕ → ℕ → Prop := fun i j k =>
        (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
      let CircularInt : Rel → Prop := fun A =>
        ∃ e : V ≃ Fin (Fintype.card V), ∀ u v w : V,
          CircOrder (e u).val (e v).val (e w).val → A u w → A u v ∧ A v w
      ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
        StrongConn A →
        (∀ v : V, NonDeg A v < 2 * (Out A v).card ∧ NonDeg A v < 2 * (In A v).card) →
        Cycle A 4 →
        (∀ v : V, 3 ≤ NonDeg A v) →
        10 ≤ Fintype.card V ∧ 30 ≤ NonEdges A →
        ¬ TwoCliques A →
        ¬ CircularInt A →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A
  let CssHalf : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
      let NonEdges : Rel → ℕ := fun A => (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
      let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
      let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F => F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
      ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A
  exact CssCore → CssHalf) := by
  classical
  dsimp only
  intro hcore V _ _ A hirr h2 h3
  have hsub_all : ∀ S : Finset V,
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        (∀ v m, 0 < m → ¬ ∃ f : ℕ → V, f 0 = v ∧ f m = v ∧
          ∀ i < m, f i ∈ S ∧ f (i + 1) ∈ S ∧ A (f i) (f (i + 1)) ∧ (f i, f (i + 1)) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · refine ⟨∅, by simp, ?_, by simp⟩
        intro u m hm ⟨f, _, _, hf⟩
        exact Finset.notMem_empty (f 0) (hf 0 hm).1
      · let W := {x : V // x ∈ S}
        have : Nonempty W := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
        let A' : W → W → Prop := fun x y => A x.val y.val
        have hirr' : ∀ i : W, ¬ A' i i := fun i => hirr i.val
        have h2' : ¬ ∃ f : Fin 2 → W, Function.Injective f ∧
            ∀ i, A' (f i) (f ⟨(i.val + 1) % 2, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) :=
          fun ⟨f, hinj, hf⟩ => h2 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
        have h3' : ¬ ∃ f : Fin 3 → W, Function.Injective f ∧
            ∀ i, A' (f i) (f ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) :=
          fun ⟨f, hinj, hf⟩ => h3 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
        have hsub' : ∀ T : Finset W, T ≠ Finset.univ →
            ∃ F : Finset (W × W),
              F ⊆ Finset.univ.filter (fun p : W × W => p.1 ∈ T ∧ p.2 ∈ T ∧ A' p.1 p.2) ∧
              (∀ v m, 0 < m → ¬ ∃ f : ℕ → W, f 0 = v ∧ f m = v ∧
                ∀ i < m, f i ∈ T ∧ f (i + 1) ∈ T ∧ A' (f i) (f (i + 1)) ∧ (f i, f (i + 1)) ∉ F) ∧
              4 * F.card ≤ (Finset.univ.filter (fun p : W × W =>
                p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card := by
          intro T hTne
          let S' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
          have hS'_sub : S' ⊆ S := by
            intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
          have hS'_card : S'.card < k := by
            rw [← hcard, Finset.card_map]
            have hTlt : T.card < (Finset.univ : Finset W).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTne⟩)
            simpa [W, Finset.card_univ, Fintype.card_coe] using hTlt
          rcases ih S'.card hS'_card S' rfl with ⟨F0, hF0_sub, hF0_acyc, hF0_card⟩
          let emb : W × W ↪ V × V := ⟨fun p => (p.1.val, p.2.val), fun p q h => by
            rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
          let F' : Finset (W × W) := Finset.univ.filter (fun p : W × W => emb p ∈ F0)
          have hF'_card : F'.card = F0.card := by
            apply Finset.card_bij (fun p _ => emb p)
            · intro p hp; exact (Finset.mem_filter.mp hp).2
            · intro p1 _ p2 _ h; exact emb.injective h
            · intro q hq
              have hq' := hF0_sub hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
              exact ⟨(⟨q.1, hS'_sub hq'.1⟩, ⟨q.2, hS'_sub hq'.2.1⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
          have hNE'_card :
              (Finset.univ.filter (fun p : W × W =>
                p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card =
              (Finset.univ.filter (fun p : V × V =>
                p.1 ∈ S' ∧ p.2 ∈ S' ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
            apply Finset.card_bij (fun p _ => emb p)
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨Finset.mem_map.mpr ⟨p.1, hp.1, rfl⟩, Finset.mem_map.mpr ⟨p.2, hp.2.1, rfl⟩,
                fun h => hp.2.2.1 (Subtype.ext h), hp.2.2.2.1, hp.2.2.2.2⟩
            · intro p1 _ p2 _ h; exact emb.injective h
            · intro q hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
              rcases Finset.mem_map.mp hq.1 with ⟨x, hxT, hxq1⟩
              rcases Finset.mem_map.mp hq.2.1 with ⟨y, hyT, hyq2⟩
              refine ⟨(x, y), ?_, Prod.ext hxq1 hyq2⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
              change x.val = q.1 at hxq1; change y.val = q.2 at hyq2
              refine ⟨hxT, hyT, fun h => hq.2.2.1 (by rw [← hxq1, ← hyq2, h]), ?_, ?_⟩
              · rw [hxq1, hyq2]; exact hq.2.2.2.1
              · rw [hxq1, hyq2]; exact hq.2.2.2.2
          refine ⟨F', ?_, ?_, ?_⟩
          · intro p hp
            have := hF0_sub (Finset.mem_filter.mp hp).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb, S', Finset.mem_map,
              Function.Embedding.coeFn_mk] at this ⊢
            rcases this.1 with ⟨x, hxT, hx⟩; rcases this.2.1 with ⟨y, hyT, hy⟩
            exact ⟨Subtype.ext hx ▸ hxT, Subtype.ext hy ▸ hyT, this.2.2⟩
          · intro u m hm ⟨f, hf0, hfm, hf⟩
            apply hF0_acyc u.val m hm
            refine ⟨fun i => (f i).val, congrArg Subtype.val hf0, congrArg Subtype.val hfm,
              fun i hi => ?_⟩
            have ⟨h1, h2'', hA, hnot⟩ := hf i hi
            exact ⟨Finset.mem_map.mpr ⟨f i, h1, rfl⟩, Finset.mem_map.mpr ⟨f (i + 1), h2'', rfl⟩,
              hA, fun hmem => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
          · rw [hF'_card, hNE'_card]; exact hF0_card
        have hexW : ∃ F' : Finset (W × W),
            (F' ⊆ Finset.univ.filter (fun p : W × W => A' p.1 p.2) ∧
             ∀ v m, 0 < m → ¬ ∃ f : ℕ → W, f 0 = v ∧ f m = v ∧
               ∀ i < m, A' (f i) (f (i + 1)) ∧ (f i, f (i + 1)) ∉ F') ∧
            4 * F'.card ≤ (Finset.univ.filter (fun p : W × W =>
              p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card := by
          by_contra hnone
          have hfail' : ∀ F' : Finset (W × W),
              (F' ⊆ Finset.univ.filter (fun p : W × W => A' p.1 p.2) ∧
               ∀ v m, 0 < m → ¬ ∃ f : ℕ → W, f 0 = v ∧ f m = v ∧
                 ∀ i < m, A' (f i) (f (i + 1)) ∧ (f i, f (i + 1)) ∉ F') →
              (Finset.univ.filter (fun p : W × W =>
                p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card < 4 * F'.card := by
            intro F' hF'; by_contra hle; exact hnone ⟨F', hF', Nat.le_of_not_lt hle⟩
          have hstrong := Conjectures.CaccettaHaggkvist.CssStrongConnAndDegreeFloor W
          dsimp only at hstrong
          have ⟨hSC, hdeg, _⟩ := hstrong A' hirr' h2' h3' (by convert hsub') (by convert hfail')
          have h4 : ∃ f : Fin 4 → W, Function.Injective f ∧
              ∀ i, A' (f i) (f ⟨(i.val + 1) % 4, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
            by_contra hn4
            have hff := Conjectures.CaccettaHaggkvist.CssFourFreeHalfBound W
            dsimp only at hff
            exact hnone (by convert hff A' hirr' h2' h3' hn4)
          have hnd3 : ∀ v : W, 3 ≤ (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A' v w ∧ ¬ A' w v)).card := by
            intro v; by_contra hlt
            have hle : (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A' v w ∧ ¬ A' w v)).card ≤ 2 := by omega
            have hk := Conjectures.CaccettaHaggkvist.CssKostochkaNondegreeThree W
            dsimp only at hk
            exact hnone (by convert (hk A' hirr' h2' h3').1 (by convert hsub') ⟨v, by convert hle⟩)
          have h10 := Conjectures.CaccettaHaggkvist.CssOrderTenFloor W
          dsimp only at h10
          have horder10 := (h10 A' hirr' h2' h3').1 (by convert hsub') (by convert hfail')
          have hnot2c : ¬ ∃ K1 K2 : Finset W,
              (∀ u ∈ K1, ∀ v ∈ K1, u ≠ v → A' u v ∨ A' v u) ∧
              (∀ u ∈ K2, ∀ v ∈ K2, u ≠ v → A' u v ∨ A' v u) ∧
              ∀ v : W, v ∈ K1 ∨ v ∈ K2 := by
            intro h2c
            have htc := Conjectures.CaccettaHaggkvist.CssTwoCliquesHalfBound.1 W
            dsimp only at htc
            exact hnone (by convert htc A' hirr' h2' h3' h2c)
          have hnotci : ¬ ∃ e : W ≃ Fin (Fintype.card W), ∀ u v w : W,
              (((e u).val < (e v).val ∧ (e v).val < (e w).val) ∨
               ((e v).val < (e w).val ∧ (e w).val < (e u).val) ∨
               ((e w).val < (e u).val ∧ (e u).val < (e v).val)) →
              A' u w → A' u v ∧ A' v w := by
            intro hci
            have hcirc := Conjectures.CaccettaHaggkvist.CssCircularIntervalHalfBound W
            dsimp only at hcirc
            exact hnone (by convert hcirc A' hirr' h2' h3' hci)
          exact hnone (by convert hcore W A' hirr' h2' h3' hSC hdeg h4 (by convert hnd3) horder10 hnot2c hnotci)
        rcases hexW with ⟨F', ⟨hF'_sub, hF'_acyc⟩, hF'_card⟩
        let emb : W × W ↪ V × V := ⟨fun p => (p.1.val, p.2.val), fun p q h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
        let F : Finset (V × V) := F'.map emb
        have hNE_eq :
            (Finset.univ.filter (fun p : W × W =>
              p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card =
            (Finset.univ.filter (fun p : V × V =>
              p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
          apply Finset.card_bij (fun p _ => emb p)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', emb] at hp ⊢
            exact ⟨p.1.property, p.2.property, fun h => hp.1 (Subtype.ext h), hp.2.1, hp.2.2⟩
          · intro p1 _ p2 _ h; exact emb.injective h
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2.1⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
            exact ⟨fun h => hq.2.2.1 (congrArg Subtype.val h), hq.2.2.2.1, hq.2.2.2.2⟩
        refine ⟨F, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_map.mp hp with ⟨q, hqF, rfl⟩
          have hq := hF'_sub hqF
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', emb] at hq ⊢
          exact ⟨q.1.property, q.2.property, hq⟩
        · intro u m hm ⟨f, hf0, hfm, hf⟩
          have huS : u ∈ S := hf0 ▸ (hf 0 hm).1
          have hfS : ∀ i ≤ m, f i ∈ S := by
            intro i hi
            by_cases hlt : i < m
            · exact (hf i hlt).1
            · have heq : i = m := by omega
              rw [heq, hfm]; exact huS
          let g : ℕ → W := fun i => if h : i ≤ m then ⟨f i, hfS i h⟩ else ⟨u, huS⟩
          apply hF'_acyc ⟨u, huS⟩ m hm
          refine ⟨g, by simp [g, hf0], by simp [g, hfm], fun i hi => ?_⟩
          have hi1 : i + 1 ≤ m := hi; have hi0 : i ≤ m := Nat.le_of_lt hi
          have ⟨_, _, hA, hnot⟩ := hf i hi
          simp only [g, hi0, hi1, dite_true, A']
          exact ⟨hA, fun hmem => hnot (Finset.mem_map.mpr ⟨_, hmem, rfl⟩)⟩
        · rw [Finset.card_map, ← hNE_eq]; exact hF'_card
  rcases hsub_all Finset.univ with ⟨F, hF_sub, hF_acyc, hF_card⟩
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro p hp; simpa using hF_sub hp
  · intro v m hm ⟨f, hf0, hfm, hf⟩
    exact hF_acyc v m hm ⟨f, hf0, hfm, fun i hi => ⟨Finset.mem_univ _, Finset.mem_univ _, hf i hi⟩⟩
  · simpa using hF_card
