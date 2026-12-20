import Mathlib

namespace CssStrongConnAux

section Directed

variable {V : Type}

private def Walk (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))

private def Acyclic (B : V → V → Prop) : Prop :=
  ∀ v m, 0 < m → ¬ Walk B m v v

private lemma walk_rank_mono {B : V → V → Prop} (rk : V → ℕ)
    (hmono : ∀ x y, B x y → rk x ≤ rk y) {m : ℕ} {f : ℕ → V}
    (hf : ∀ i < m, B (f i) (f (i + 1))) : ∀ i ≤ m, rk (f 0) ≤ rk (f i) := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ k ih =>
    exact le_trans (ih (Nat.le_of_succ_le hi)) (hmono _ _ (hf k hi))

private lemma walk_rank_const_of_closed {B : V → V → Prop} (rk : V → ℕ)
    (hmono : ∀ x y, B x y → rk x ≤ rk y) {m : ℕ} {f : ℕ → V}
    (hclosed : f m = f 0) (hf : ∀ i < m, B (f i) (f (i + 1))) :
    ∀ i ≤ m, rk (f i) = rk (f 0) := by
  intro i hi
  have h1 : rk (f 0) ≤ rk (f i) := walk_rank_mono rk hmono hf i hi
  have h2 : rk (f i) ≤ rk (f m) := by
    have hshift : ∀ j ≤ m - i, rk (f i) ≤ rk (f (i + j)) := by
      intro j hj
      induction j with
      | zero => exact le_rfl
      | succ k ih =>
        have hik : i + k < m := by omega
        exact le_trans (ih (Nat.le_of_succ_le hj)) (hmono _ _ (hf (i + k) hik))
    have := hshift (m - i) le_rfl
    rwa [Nat.add_sub_of_le hi] at this
  rw [hclosed] at h2
  exact le_antisymm h2 h1

private lemma walk_snoc {A : V → V → Prop} {m : ℕ} {u x y : V}
    (hw : Walk A m u x) (hxy : A x y) : Walk A (m + 1) u y := by
  rcases hw with ⟨f, hf0, hfm, hf⟩
  refine ⟨fun i => if i ≤ m then f i else y, ?_, ?_, ?_⟩
  · simp [hf0]
  · simp
  · intro i hi
    by_cases hlt : i < m
    · have hi0 : i ≤ m := Nat.le_of_lt hlt
      have hi1 : i + 1 ≤ m := hlt
      simp only [hi0, hi1, ↓reduceIte]
      exact hf i hlt
    · have him : i = m := by omega
      subst him
      have hnot : ¬ (i + 1 ≤ i) := by omega
      simp only [le_refl, hnot, ↓reduceIte, hfm]
      exact hxy

private lemma cut_bound [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (hsub : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card)
    (hfail : ∀ F : Finset (V × V),
      (F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) ∧
       Acyclic (fun u v => A u v ∧ (u, v) ∉ F)) →
      (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card <
        4 * F.card)
    (S : Finset V) (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card <
      2 * (Finset.univ.filter (fun p : V × V => p.1 ∉ S ∧ p.2 ∈ S ∧ A p.1 p.2)).card := by
  classical
  let T : Finset V := Sᶜ
  have hTnu : T ≠ Finset.univ := by
    intro h
    rcases hSne with ⟨x, hx⟩
    have hxT : x ∈ T := h ▸ Finset.mem_univ x
    exact (Finset.mem_compl.mp hxT) hx
  rcases hsub S hSnu with ⟨F_S, hFS_sub, hFS_acyc, hFS_card⟩
  rcases hsub T hTnu with ⟨F_T, hFT_sub, hFT_acyc, hFT_card⟩
  let B : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ∉ S ∧ p.2 ∈ S ∧ A p.1 p.2)
  let F : Finset (V × V) := F_S ∪ F_T ∪ B
  have hF_sub : F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · have := hFS_sub hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
        exact this.2.2
      · have := hFT_sub hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
        exact this.2.2
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2.2
  have hF_acyc : Acyclic (fun u v => A u v ∧ (u, v) ∉ F) := by
    let rk : V → ℕ := fun x => if x ∈ S then 0 else 1
    have hmono : ∀ x y, (A x y ∧ (x, y) ∉ F) → rk x ≤ rk y := by
      intro x y ⟨hxy, hnot⟩
      by_cases hx : x ∈ S
      · simp [rk, hx]
      · by_cases hy : y ∈ S
        · exfalso
          apply hnot
          exact Finset.mem_union_right _ (by simp [B, hx, hy, hxy])
        · simp [rk, hx, hy]
    intro u m hm ⟨f, hf0, hfm, hf⟩
    have hconst : ∀ i ≤ m, rk (f i) = rk u := by
      intro i hi
      have := walk_rank_const_of_closed rk hmono (hfm.trans hf0.symm) hf i hi
      rwa [hf0] at this
    by_cases hu : u ∈ S
    · apply hFS_acyc u m hm
      refine ⟨f, hf0, hfm, fun i hi => ?_⟩
      have hiS : f i ∈ S := by
        have h := hconst i (Nat.le_of_lt hi)
        simp only [rk, hu, ↓reduceIte] at h
        by_contra hno
        simp [hno] at h
      have hi1S : f (i + 1) ∈ S := by
        have h := hconst (i + 1) hi
        simp only [rk, hu, ↓reduceIte] at h
        by_contra hno
        simp [hno] at h
      have ⟨hA, hnot⟩ := hf i hi
      exact ⟨hiS, hi1S, hA, fun hmem => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))⟩
    · apply hFT_acyc u m hm
      refine ⟨f, hf0, hfm, fun i hi => ?_⟩
      have hiT : f i ∈ T := by
        have h := hconst i (Nat.le_of_lt hi)
        simp only [rk, hu, ↓reduceIte] at h
        rw [Finset.mem_compl]
        intro hmem
        simp [hmem] at h
      have hi1T : f (i + 1) ∈ T := by
        have h := hconst (i + 1) hi
        simp only [rk, hu, ↓reduceIte] at h
        rw [Finset.mem_compl]
        intro hmem
        simp [hmem] at h
      have ⟨hA, hnot⟩ := hf i hi
      exact ⟨hiT, hi1T, hA, fun hmem => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))⟩
  have hlt := hfail F ⟨hF_sub, hF_acyc⟩
  let NE_all := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let NE_S := Finset.univ.filter (fun p : V × V =>
    p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let NE_T := Finset.univ.filter (fun p : V × V =>
    p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let Cut1 := Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let Cut2 := Finset.univ.filter (fun p : V × V => p.1 ∉ S ∧ p.2 ∈ S ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  have hCut_eq : Cut2.card = Cut1.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Cut1, Cut2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.2, hp.2.2.1⟩
    · intro p1 _ p2 _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h2 h1
    · intro q hq
      simp only [Cut1, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [Cut2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2], rfl⟩
  have hsub_all : NE_S ∪ NE_T ∪ Cut1 ∪ Cut2 ⊆ NE_all := by
    intro p hp
    simp only [NE_all, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hp with hp | hp
        · simp only [NE_S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2.2
        · simp only [NE_T, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2.2
      · simp only [Cut1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨fun h => hp.2.1 (h ▸ hp.1), hp.2.2⟩
    · simp only [Cut2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨fun h => hp.1 (h.symm ▸ hp.2.1), hp.2.2⟩
  have hd1 : Disjoint NE_S NE_T := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [NE_S, NE_T, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp1 hp2
    exact hp2.1 hp1.1
  have hd2 : Disjoint (NE_S ∪ NE_T) Cut1 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Cut1, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases Finset.mem_union.mp hp1 with hp1 | hp1
    · simp only [NE_S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      exact hp2.2.1 hp1.2.1
    · simp only [NE_T, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp1
      exact hp1.1 hp2.1
  have hd3 : Disjoint (NE_S ∪ NE_T ∪ Cut1) Cut2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Cut2, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases Finset.mem_union.mp hp1 with hp1 | hp1
    · rcases Finset.mem_union.mp hp1 with hp1 | hp1
      · simp only [NE_S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
        exact hp2.1 hp1.1
      · simp only [NE_T, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp1
        exact hp1.2.1 hp2.2.1
    · simp only [Cut1, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      exact hp2.1 hp1.1
  have hNE_le : NE_S.card + NE_T.card + Cut1.card + Cut2.card ≤ NE_all.card := by
    have h := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hd3,
        Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1] at h
    exact h
  have hF_le : F.card ≤ F_S.card + F_T.card + B.card := by
    calc F.card ≤ (F_S ∪ F_T).card + B.card := Finset.card_union_le _ _
      _ ≤ F_S.card + F_T.card + B.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  change NE_all.card < 4 * F.card at hlt
  change 4 * F_S.card ≤ NE_S.card at hFS_card
  change 4 * F_T.card ≤ NE_T.card at hFT_card
  change Cut1.card < 2 * B.card
  omega

end Directed

end CssStrongConnAux

theorem Conjectures.CaccettaHaggkvist.CssStrongConnAndDegreeFloor : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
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
    let CutNonEdges : Rel → Finset V → ℕ := fun A S =>
      (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    let BackArcs : Rel → Finset V → ℕ := fun A S =>
      (Finset.univ.filter (fun p : V × V => p.1 ∉ S ∧ p.2 ∈ S ∧ A p.1 p.2)).card
    let SubCss : Rel → Finset V → Prop := fun A S =>
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
      (∀ S : Finset V, S ≠ Finset.univ → SubCss A S) →
      (∀ F : Finset (V × V), FeedbackSet A F → NonEdges A < 4 * F.card) →
      StrongConn A ∧
      (∀ v : V, NonDeg A v < 2 * (Out A v).card ∧ NonDeg A v < 2 * (In A v).card) ∧
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → CutNonEdges A S < 2 * BackArcs A S)) := by
  classical
  intro V _ _
  dsimp only
  intro A hirr _ _ hsub hfail
  have hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card <
        2 * (Finset.univ.filter (fun p : V × V => p.1 ∉ S ∧ p.2 ∈ S ∧ A p.1 p.2)).card :=
    CssStrongConnAux.cut_bound A hsub hfail
  refine ⟨?_, ?_, hcut⟩
  · -- StrongConn A
    intro u v
    by_contra hnot
    have huv : u ≠ v := fun h => hnot (Or.inl h)
    have hnowalk : ∀ m, 0 < m → ¬ CssStrongConnAux.Walk A m u v := fun m hm hw =>
      hnot (Or.inr ⟨m, hm, hw⟩)
    let R : Finset V := Finset.univ.filter (fun x : V => x = u ∨ ∃ m, 0 < m ∧ CssStrongConnAux.Walk A m u x)
    let S : Finset V := Rᶜ
    have huR : u ∈ R := by simp [R]
    have hvR : v ∉ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨Ne.symm huv, fun ⟨m, hm, hw⟩ => hnowalk m hm hw⟩
    have hSne : S.Nonempty := ⟨v, Finset.mem_compl.mpr hvR⟩
    have hSnu : S ≠ Finset.univ := fun h =>
      (Finset.mem_compl.mp (show u ∈ Rᶜ by change u ∈ S; rw [h]; exact Finset.mem_univ u)) huR
    have hB0 : (Finset.univ.filter (fun p : V × V => p.1 ∉ S ∧ p.2 ∈ S ∧ A p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not] at hp
      rcases hp with ⟨hp1R, hp2nR, hA⟩
      apply hp2nR
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1R ⊢
      rcases hp1R with rfl | ⟨m, hm, hw⟩
      · right
        refine ⟨1, Nat.one_pos, fun i => if i = 0 then p.1 else p.2, by simp, by simp, ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hA
      · right
        exact ⟨m + 1, Nat.succ_pos m, CssStrongConnAux.walk_snoc hw hA⟩
    have hlt := hcut S hSne hSnu
    rw [hB0] at hlt
    omega
  · -- Degree floors
    intro v
    have hv_nu : ({v} : Finset V) ≠ Finset.univ := by
      intro h
      have h0 : (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card <
          4 * (∅ : Finset (V × V)).card := by
        apply hfail ∅
        refine ⟨Finset.empty_subset _, ?_⟩
        intro u m hm ⟨f, _, _, hf⟩
        have h0 := (hf 0 hm).1
        have hf0 : f 0 = v := Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ (f 0))
        have hf1 : f 1 = v := Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ (f 1))
        rw [hf0, hf1] at h0
        exact hirr v h0
      simp at h0
    constructor
    · -- NonDeg A v < 2 * (Out A v).card using S = {v}ᶜ
      let S : Finset V := ({v} : Finset V)ᶜ
      have hSne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hv_nu
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hxv
        have hxS : x ∈ S := Finset.mem_compl.mpr hxv
        rw [hempty] at hxS
        exact Finset.notMem_empty x hxS
      have hSnu : S ≠ Finset.univ := by
        intro h
        have hvS : v ∈ S := h ▸ Finset.mem_univ v
        exact (Finset.mem_compl.mp hvS) (Finset.mem_singleton_self v)
      have hlt := hcut S hSne hSnu
      have hCut_eq :
          (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card =
          (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            Finset.mem_singleton, not_not] at hp ⊢
          rcases hp with ⟨h1, rfl, h2, h3⟩
          exact ⟨h1, h3, h2⟩
        · intro p1 hp1 p2 hp2 h
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            Finset.mem_singleton, not_not] at hp1 hp2
          exact Prod.ext h (hp1.2.1.trans hp2.2.1.symm)
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨(w, v), by simp [S, hw.1, hw.2.1, hw.2.2], rfl⟩
      have hBack_eq :
          (Finset.univ.filter (fun p : V × V => p.1 ∉ S ∧ p.2 ∈ S ∧ A p.1 p.2)).card =
          (Finset.univ.filter (A v)).card := by
        apply Finset.card_bij (fun p _ => p.2)
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            Finset.mem_singleton, not_not] at hp ⊢
          rcases hp with ⟨rfl, _, hA⟩
          exact hA
        · intro p1 hp1 p2 hp2 h
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            Finset.mem_singleton, not_not] at hp1 hp2
          exact Prod.ext (hp1.1.trans hp2.1.symm) h
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hwv : w ≠ v := fun h => hirr v (h ▸ hw)
          exact ⟨(v, w), by simp [S, hwv, hw], rfl⟩
      rw [hCut_eq, hBack_eq] at hlt
      exact hlt
    · -- NonDeg A v < 2 * (In A v).card using S = {v}
      have hlt := hcut {v} (Finset.singleton_nonempty v) hv_nu
      have hCut_eq :
          (Finset.univ.filter (fun p : V × V =>
            p.1 ∈ ({v} : Finset V) ∧ p.2 ∉ ({v} : Finset V) ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card =
          (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card := by
        apply Finset.card_bij (fun p _ => p.2)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp ⊢
          rcases hp with ⟨rfl, h2, h3, h4⟩
          exact ⟨h2, h3, h4⟩
        · intro p1 hp1 p2 hp2 h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp1 hp2
          exact Prod.ext (hp1.1.trans hp2.1.symm) h
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨(v, w), by simp [hw.1, hw.2.1, hw.2.2], rfl⟩
      have hBack_eq :
          (Finset.univ.filter (fun p : V × V =>
            p.1 ∉ ({v} : Finset V) ∧ p.2 ∈ ({v} : Finset V) ∧ A p.1 p.2)).card =
          (Finset.univ.filter (fun u => A u v)).card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp ⊢
          rcases hp with ⟨_, rfl, hA⟩
          exact hA
        · intro p1 hp1 p2 hp2 h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp1 hp2
          exact Prod.ext h (hp1.2.1.trans hp2.2.1.symm)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have huv : u ≠ v := fun h => hirr v (h ▸ hu)
          exact ⟨(u, v), by simp [huv, hu], rfl⟩
      rw [hCut_eq, hBack_eq] at hlt
      exact hlt
