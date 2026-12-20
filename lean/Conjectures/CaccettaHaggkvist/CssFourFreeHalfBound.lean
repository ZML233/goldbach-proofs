import Mathlib

namespace CssFourFreeAux

section Directed

variable {V : Type}

private def Walk (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))

private def Cycle (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private def Acyclic (B : V → V → Prop) : Prop :=
  ∀ v m, 0 < m → ¬ Walk B m v v

private lemma no_two_cycle {A : V → V → Prop} (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2)
    {x y : V} (hxy : A x y) : ¬ A y x := by
  intro hyx
  have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
  apply h2
  refine ⟨fun i => if i.val = 0 then x else y, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simpa using (by first | exact hxy | exact hyx)

private lemma no_three_cycle {A : V → V → Prop} (hirr : ∀ i, ¬ A i i) (h3 : ¬ Cycle A 3)
    {x y z : V} (hxy : A x y) (hyz : A y z) : ¬ A z x := by
  intro hzx
  have hxy_ne : x ≠ y := fun h => hirr x (h ▸ hxy)
  have hyz_ne : y ≠ z := fun h => hirr y (h ▸ hyz)
  have hzx_ne : z ≠ x := fun h => hirr z (h ▸ hzx)
  apply h3
  refine ⟨fun i => if i.val = 0 then x else if i.val = 1 then y else z, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i; fin_cases i <;> simpa using (by first | exact hxy | exact hyz | exact hzx)

private lemma no_four_cycle {A : V → V → Prop} (hirr : ∀ i, ¬ A i i)
    (h4 : ¬ Cycle A 4) {a b c d : V} (hab : A a b) (hbc : A b c) (hcd : A c d)
    (hac : a ≠ c) (hbd : b ≠ d) : ¬ A d a := by
  intro hda
  have hab_ne : a ≠ b := fun h => hirr a (h ▸ hab)
  have hbc_ne : b ≠ c := fun h => hirr b (h ▸ hbc)
  have hcd_ne : c ≠ d := fun h => hirr c (h ▸ hcd)
  have hda_ne : d ≠ a := fun h => hirr d (h ▸ hda)
  apply h4
  refine ⟨fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d,
    ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i; fin_cases i <;> simpa using (by first | exact hab | exact hbc | exact hcd | exact hda)

private lemma walk_rank_mono {B : V → V → Prop} (rk : V → ℕ)
    (hmono : ∀ x y, B x y → rk x ≤ rk y) {m : ℕ} {f : ℕ → V}
    (hf : ∀ i < m, B (f i) (f (i + 1))) : ∀ i ≤ m, rk (f 0) ≤ rk (f i) := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hi)) (hmono _ _ (hf k hi))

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
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
      · have := hFT_sub hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; exact this.2.2
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2.2
  have hF_acyc : Acyclic (fun u v => A u v ∧ (u, v) ∉ F) := by
    let rk : V → ℕ := fun x => if x ∈ S then 0 else 1
    have hmono : ∀ x y, (A x y ∧ (x, y) ∉ F) → rk x ≤ rk y := by
      intro x y ⟨hxy, hnot⟩
      by_cases hx : x ∈ S
      · simp [rk, hx]
      · by_cases hy : y ∈ S
        · exfalso; apply hnot; exact Finset.mem_union_right _ (by simp [B, hx, hy, hxy])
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
        have h := hconst i (Nat.le_of_lt hi); simp only [rk, hu, ↓reduceIte] at h
        by_contra hno; simp [hno] at h
      have hi1S : f (i + 1) ∈ S := by
        have h := hconst (i + 1) hi; simp only [rk, hu, ↓reduceIte] at h
        by_contra hno; simp [hno] at h
      have ⟨hA, hnot⟩ := hf i hi
      exact ⟨hiS, hi1S, hA, fun hmem => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))⟩
    · apply hFT_acyc u m hm
      refine ⟨f, hf0, hfm, fun i hi => ?_⟩
      have hiT : f i ∈ T := by
        have h := hconst i (Nat.le_of_lt hi); simp only [rk, hu, ↓reduceIte] at h
        rw [Finset.mem_compl]; intro hmem; simp [hmem] at h
      have hi1T : f (i + 1) ∈ T := by
        have h := hconst (i + 1) hi; simp only [rk, hu, ↓reduceIte] at h
        rw [Finset.mem_compl]; intro hmem; simp [hmem] at h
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
    · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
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
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [NE_S, NE_T, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp1 hp2
    exact hp2.1 hp1.1
  have hd2 : Disjoint (NE_S ∪ NE_T) Cut1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Cut1, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases Finset.mem_union.mp hp1 with hp1 | hp1
    · simp only [NE_S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact hp2.2.1 hp1.2.1
    · simp only [NE_T, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp1
      exact hp1.1 hp2.1
  have hd3 : Disjoint (NE_S ∪ NE_T ∪ Cut1) Cut2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Cut2, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases Finset.mem_union.mp hp1 with hp1 | hp1
    · rcases Finset.mem_union.mp hp1 with hp1 | hp1
      · simp only [NE_S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact hp2.1 hp1.1
      · simp only [NE_T, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp1
        exact hp1.2.1 hp2.2.1
    · simp only [Cut1, Finset.mem_filter, Finset.mem_univ, true_and] at hp1; exact hp2.1 hp1.1
  have hNE_le : NE_S.card + NE_T.card + Cut1.card + Cut2.card ≤ NE_all.card := by
    have h := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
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

private lemma no_minimal_counterexample [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3) (h4 : ¬ Cycle A 4)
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
        4 * F.card) : False := by
  classical
  have hcut := cut_bound A hsub hfail
  -- Every vertex has positive indegree and outdegree
  have hv_nu : ∀ v : V, ({v} : Finset V) ≠ Finset.univ := by
    intro v h
    have h0 := hfail ∅ ⟨Finset.empty_subset _, fun u m hm ⟨f, _, _, hf⟩ => by
      have h0 := (hf 0 hm).1
      have hf0 : f 0 = v := Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ (f 0))
      have hf1 : f 1 = v := Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ (f 1))
      rw [hf0, hf1] at h0; exact hirr v h0⟩
    simp at h0
  have hin_pos : ∀ v : V, ∃ u : V, A u v := by
    intro v
    have hlt := hcut {v} (Finset.singleton_nonempty v) (hv_nu v)
    have hpos : 0 < (Finset.univ.filter (fun p : V × V =>
        p.1 ∉ ({v} : Finset V) ∧ p.2 ∈ ({v} : Finset V) ∧ A p.1 p.2)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp
    exact ⟨p.1, hp.2.1 ▸ hp.2.2⟩
  have hout_pos : ∀ v : V, ∃ u : V, A v u := by
    intro v
    let S : Finset V := ({v} : Finset V)ᶜ
    have hSne : S.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      apply hv_nu v; ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx; have hxS : x ∈ S := Finset.mem_compl.mpr hx
      rw [he] at hxS; exact Finset.notMem_empty x hxS
    have hSnu : S ≠ Finset.univ := fun h =>
      (Finset.mem_compl.mp (show v ∈ ({v} : Finset V)ᶜ by change v ∈ S; rw [h]; exact Finset.mem_univ v))
        (Finset.mem_singleton_self v)
    have hlt := hcut S hSne hSnu
    have hpos : 0 < (Finset.univ.filter (fun p : V × V => p.1 ∉ S ∧ p.2 ∈ S ∧ A p.1 p.2)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_singleton, not_not] at hp
    exact ⟨p.2, hp.1 ▸ hp.2.2⟩
  -- Define forward and backward 2-step balls
  let N2p : V → Finset V := fun v =>
    Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)
  let N2m : V → Finset V := fun v =>
    Finset.univ.filter (fun w => w ≠ v ∧ ¬ A w v ∧ ∃ u, A w u ∧ A u v)
  let B2p : V → Finset V := fun v =>
    Finset.univ.filter (fun w => w = v ∨ A v w ∨ ∃ u, A v u ∧ A u w)
  let B2m : V → Finset V := fun v =>
    Finset.univ.filter (fun w => w = v ∨ A w v ∨ ∃ u, A w u ∧ A u v)
  -- For every v, (B2p v)ᶜ and B2m v are nonempty proper subsets
  have hB2p_compl_ne : ∀ v : V, (B2p v)ᶜ.Nonempty := by
    intro v
    rcases hin_pos v with ⟨u, huv⟩
    refine ⟨u, Finset.mem_compl.mpr ?_⟩
    simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    refine ⟨fun h => hirr v (h ▸ huv), no_two_cycle hirr h2 huv, ?_⟩
    rintro ⟨z, hvz, hzu⟩
    exact no_three_cycle hirr h3 hvz hzu huv
  have hB2p_compl_nu : ∀ v : V, (B2p v)ᶜ ≠ Finset.univ := by
    intro v h
    have hv : v ∈ (B2p v)ᶜ := h ▸ Finset.mem_univ v
    exact (Finset.mem_compl.mp hv) (by simp [B2p])
  have hB2m_ne : ∀ v : V, (B2m v).Nonempty := fun v => ⟨v, by simp [B2m]⟩
  have hB2m_nu : ∀ v : V, B2m v ≠ Finset.univ := by
    intro v h
    rcases hout_pos v with ⟨u, hvu⟩
    have hu : u ∈ B2m v := h ▸ Finset.mem_univ u
    simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with heq | huv | ⟨z, huz, hzv⟩
    · exact hirr v (heq ▸ hvu)
    · exact no_two_cycle hirr h2 hvu huv
    · exact no_three_cycle hirr h3 hvu huz hzv
  -- Define T⁺ and T⁻ as Finsets of V × V × V
  let Tp : Finset (V × V × V) := Finset.univ.filter (fun t =>
    t.2.1 ∈ B2p t.1 ∧ t.2.2 ∉ B2p t.1 ∧ A t.2.1 t.2.2)
  let Tm : Finset (V × V × V) := Finset.univ.filter (fun t =>
    t.2.1 ∉ B2m t.1 ∧ t.2.2 ∈ B2m t.1 ∧ A t.2.1 t.2.2)
  -- Characterize elements of Tp: t.2.1 must be in N2p t.1
  have hTp_N2p : ∀ t ∈ Tp, t.2.1 ∈ N2p t.1 := by
    intro t ht
    simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨h1, h2', hA⟩
    simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [N2p, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h1 with heq | hAv | hex
    · exfalso; apply h2'; simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inl (heq ▸ hA))
    · exfalso; apply h2'; simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨t.2.1, hAv, hA⟩)
    · refine ⟨?_, ?_, hex⟩
      · intro heq; apply h2'; simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl (heq ▸ hA))
      · intro hAv; apply h2'; simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨t.2.1, hAv, hA⟩)
  -- Characterize elements of Tm: t.2.2 must be in N2m t.1
  have hTm_N2m : ∀ t ∈ Tm, t.2.2 ∈ N2m t.1 := by
    intro t ht
    simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨h1, h2', hA⟩
    simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and] at h2'
    simp only [N2m, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h2' with heq | hAv | hex
    · exfalso; apply h1; simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inl (heq ▸ hA))
    · exfalso; apply h1; simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨t.2.2, hA, hAv⟩)
    · refine ⟨?_, ?_, hex⟩
      · intro heq; apply h1; simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl (heq ▸ hA))
      · intro hAv; apply h1; simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨t.2.2, hA, hAv⟩)
  -- Total forward and backward cut non-edges as Finsets of V × V × V
  let CutP : Finset (V × V × V) := Finset.univ.filter (fun t =>
    t.2.1 ∉ B2p t.1 ∧ t.2.2 ∈ B2p t.1 ∧ ¬ A t.2.1 t.2.2 ∧ ¬ A t.2.2 t.2.1)
  let CutM : Finset (V × V × V) := Finset.univ.filter (fun t =>
    t.2.1 ∈ B2m t.1 ∧ t.2.2 ∉ B2m t.1 ∧ ¬ A t.2.1 t.2.2 ∧ ¬ A t.2.2 t.2.1)
  -- Step 1: CutP.card < 2 * Tp.card and CutM.card < 2 * Tm.card
  have hCutP_lt : CutP.card < 2 * Tp.card := by
    have hsum1 : CutP.card = ∑ v : V,
        (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ (B2p v)ᶜ ∧ p.2 ∉ (B2p v)ᶜ ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
      have hcard_eq : CutP.card = (Finset.univ.sigma fun v : V =>
          Finset.univ.filter (fun p : V × V =>
            p.1 ∈ (B2p v)ᶜ ∧ p.2 ∉ (B2p v)ᶜ ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        apply Finset.card_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩)
        · intro t ht
          simp only [CutP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
            Finset.mem_compl, not_not] at ht ⊢
          exact ht
        · intro t1 _ t2 _ h
          rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2'⟩
          rcases Prod.mk.inj (eq_of_heq h2') with ⟨ha, hb⟩
          exact Prod.ext h1 (Prod.ext ha hb)
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_compl, not_not] at hs
          exact ⟨(s.1, s.2.1, s.2.2), by simp [CutP, hs], rfl⟩
      rw [hcard_eq, Finset.card_sigma]
    have hsum2 : Tp.card = ∑ v : V,
        (Finset.univ.filter (fun p : V × V =>
          p.1 ∉ (B2p v)ᶜ ∧ p.2 ∈ (B2p v)ᶜ ∧ A p.1 p.2)).card := by
      have hcard_eq : Tp.card = (Finset.univ.sigma fun v : V =>
          Finset.univ.filter (fun p : V × V =>
            p.1 ∉ (B2p v)ᶜ ∧ p.2 ∈ (B2p v)ᶜ ∧ A p.1 p.2)).card := by
        apply Finset.card_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩)
        · intro t ht
          simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
            Finset.mem_compl, not_not] at ht ⊢
          exact ht
        · intro t1 _ t2 _ h
          rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2'⟩
          rcases Prod.mk.inj (eq_of_heq h2') with ⟨ha, hb⟩
          exact Prod.ext h1 (Prod.ext ha hb)
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_compl, not_not] at hs
          exact ⟨(s.1, s.2.1, s.2.2), by simp [Tp, hs], rfl⟩
      rw [hcard_eq, Finset.card_sigma]
    rw [hsum1, hsum2, Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ =>
      hcut (B2p v)ᶜ (hB2p_compl_ne v) (hB2p_compl_nu v))
  have hCutM_lt : CutM.card < 2 * Tm.card := by
    have hsum1 : CutM.card = ∑ v : V,
        (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ B2m v ∧ p.2 ∉ B2m v ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
      have hcard_eq : CutM.card = (Finset.univ.sigma fun v : V =>
          Finset.univ.filter (fun p : V × V =>
            p.1 ∈ B2m v ∧ p.2 ∉ B2m v ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        apply Finset.card_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩)
        · intro t ht
          simp only [CutM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at ht ⊢
          exact ht
        · intro t1 _ t2 _ h
          rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2'⟩
          rcases Prod.mk.inj (eq_of_heq h2') with ⟨ha, hb⟩
          exact Prod.ext h1 (Prod.ext ha hb)
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact ⟨(s.1, s.2.1, s.2.2), by simp [CutM, hs], rfl⟩
      rw [hcard_eq, Finset.card_sigma]
    have hsum2 : Tm.card = ∑ v : V,
        (Finset.univ.filter (fun p : V × V =>
          p.1 ∉ B2m v ∧ p.2 ∈ B2m v ∧ A p.1 p.2)).card := by
      have hcard_eq : Tm.card = (Finset.univ.sigma fun v : V =>
          Finset.univ.filter (fun p : V × V =>
            p.1 ∉ B2m v ∧ p.2 ∈ B2m v ∧ A p.1 p.2)).card := by
        apply Finset.card_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩)
        · intro t ht
          simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at ht ⊢
          exact ht
        · intro t1 _ t2 _ h
          rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2'⟩
          rcases Prod.mk.inj (eq_of_heq h2') with ⟨ha, hb⟩
          exact Prod.ext h1 (Prod.ext ha hb)
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact ⟨(s.1, s.2.1, s.2.2), by simp [Tm, hs], rfl⟩
      rw [hcard_eq, Finset.card_sigma]
    rw [hsum1, hsum2, Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ =>
      hcut (B2m v) (hB2m_ne v) (hB2m_nu v))
  -- Step 2: 2 * Tm.card ≤ CutP.card via two disjoint injections into CutP
  let imgM1 : Finset (V × V × V) := Tm.image (fun t => (t.2.1, t.1, t.2.2))
  let imgM2 : Finset (V × V × V) := Tm.image (fun t => (t.2.2, t.2.1, t.1))
  have himgM1_card : imgM1.card = Tm.card := by
    apply Finset.card_image_of_injective
    intro a b h
    rcases Prod.mk.inj h with ⟨h1, h2'⟩
    rcases Prod.mk.inj h2' with ⟨h2'', h3'⟩
    exact Prod.ext h2'' (Prod.ext h1 h3')
  have himgM2_card : imgM2.card = Tm.card := by
    apply Finset.card_image_of_injective
    intro a b h
    rcases Prod.mk.inj h with ⟨h1, h2'⟩
    rcases Prod.mk.inj h2' with ⟨h2'', h3'⟩
    exact Prod.ext h3' (Prod.ext h2'' h1)
  have himgM1_sub : imgM1 ⊆ CutP := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    have hu := hTm_N2m t ht
    simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [N2m, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨huy, hnAuy, x, hux, hxy⟩
    simp only [CutP, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, hnAuy⟩
    · simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro heq; exact ht.1 (by simp [B2m, heq])
      · intro hAvy; exact ht.1 (by simp [B2m, hAvy])
      · rintro ⟨z, hvz, hzy⟩; exact ht.1 (by simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr (Or.inr ⟨z, hvz, hzy⟩))
    · simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr (Or.inl ht.2.2)
    · exact no_three_cycle hirr h3 hux hxy
  have himgM2_sub : imgM2 ⊆ CutP := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    have hu := hTm_N2m t ht
    simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [N2m, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨huy, hnAuy, x, hux, hxy⟩
    simp only [CutP, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨fun h => hirr _ (h ▸ ht.2.2), no_two_cycle hirr h2 ht.2.2, ?_⟩
      rintro ⟨z, huz, hzv⟩; exact no_three_cycle hirr h3 ht.2.2 huz hzv
    · simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨x, hux, hxy⟩)
    · intro hAvy; exact ht.1 (by simp [B2m, hAvy])
    · have hvx : t.2.1 ≠ x := fun h => by
        subst h; exact no_two_cycle hirr h2 ht.2.2 hux
      exact no_four_cycle hirr h4 ht.2.2 hux hxy hvx huy
  have himgM_disj : Disjoint imgM1 imgM2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨t2, ht2, hEq⟩
    rcases Prod.mk.inj hEq with ⟨h1, h2'⟩
    rcases Prod.mk.inj h2' with ⟨_, h3'⟩
    have hu2 := hTm_N2m t2 ht2
    simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and] at ht1
    simp only [N2m, Finset.mem_filter, Finset.mem_univ, true_and] at hu2
    rw [← h1, ← h3'] at ht1
    exact hu2.2.1 ht1.2.2
  have h2Tm_le : 2 * Tm.card ≤ CutP.card := by
    have h := Finset.card_le_card (Finset.union_subset himgM1_sub himgM2_sub)
    rw [Finset.card_union_of_disjoint himgM_disj, himgM1_card, himgM2_card] at h
    omega
  -- Step 3: 2 * Tp.card ≤ CutM.card via two disjoint injections into CutM
  let imgP1 : Finset (V × V × V) := Tp.image (fun t => (t.2.2, t.2.1, t.1))
  let imgP2 : Finset (V × V × V) := Tp.image (fun t => (t.2.1, t.1, t.2.2))
  have himgP1_card : imgP1.card = Tp.card := by
    apply Finset.card_image_of_injective
    intro a b h
    rcases Prod.mk.inj h with ⟨h1, h2'⟩
    rcases Prod.mk.inj h2' with ⟨h2'', h3'⟩
    exact Prod.ext h3' (Prod.ext h2'' h1)
  have himgP2_card : imgP2.card = Tp.card := by
    apply Finset.card_image_of_injective
    intro a b h
    rcases Prod.mk.inj h with ⟨h1, h2'⟩
    rcases Prod.mk.inj h2' with ⟨h2'', h3'⟩
    exact Prod.ext h2'' (Prod.ext h1 h3')
  have himgP1_sub : imgP1 ⊆ CutM := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    have hx := hTp_N2p t ht
    simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [N2p, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hxv, hnAvx, u, hvu, hux⟩
    simp only [CutM, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, hnAvx⟩
    · simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr (Or.inl ht.2.2)
    · simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro heq; exact ht.2.1 (by simp [B2p, heq])
      · intro hAvy; exact ht.2.1 (by simp [B2p, hAvy])
      · rintro ⟨z, hvz, hzy⟩; exact ht.2.1 (by simp only [B2p, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr (Or.inr ⟨z, hvz, hzy⟩))
    · exact no_three_cycle hirr h3 hvu hux
  have himgP2_sub : imgP2 ⊆ CutM := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    have hx := hTp_N2p t ht
    simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [N2p, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hxv, hnAvx, u, hvu, hux⟩
    simp only [CutM, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨u, hvu, hux⟩)
    · simp only [B2m, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨fun h => hirr _ (h ▸ ht.2.2), no_two_cycle hirr h2 ht.2.2, ?_⟩
      rintro ⟨z, hyz, hzx⟩; exact no_three_cycle hirr h3 ht.2.2 hyz hzx
    · intro hAvy; exact ht.2.1 (by simp [B2p, hAvy])
    · have huy : u ≠ t.2.2 := fun h => by
        subst h; exact no_two_cycle hirr h2 hux ht.2.2
      exact no_four_cycle hirr h4 hvu hux ht.2.2 hxv.symm huy
  have himgP_disj : Disjoint imgP1 imgP2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨t2, ht2, hEq⟩
    rcases Prod.mk.inj hEq with ⟨h1, h2'⟩
    rcases Prod.mk.inj h2' with ⟨h2'', _⟩
    have hx2 := hTp_N2p t2 ht2
    simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and] at ht1
    simp only [N2p, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    rw [← h1, ← h2''] at ht1
    exact hx2.2.1 ht1.2.2
  have h2Tp_le : 2 * Tp.card ≤ CutM.card := by
    have h := Finset.card_le_card (Finset.union_subset himgP1_sub himgP2_sub)
    rw [Finset.card_union_of_disjoint himgP_disj, himgP1_card, himgP2_card] at h
    omega
  omega

private lemma sub_four_free [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3) (h4 : ¬ Cycle A 4) :
    ∀ S : Finset V,
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
  classical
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
      have h2' : ¬ Cycle A' 2 := fun ⟨f, hinj, hf⟩ =>
        h2 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
      have h3' : ¬ Cycle A' 3 := fun ⟨f, hinj, hf⟩ =>
        h3 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
      have h4' : ¬ Cycle A' 4 := fun ⟨f, hinj, hf⟩ =>
        h4 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
      have hsub' : ∀ T : Finset W, T ≠ Finset.univ →
          ∃ F : Finset (W × W),
            F ⊆ Finset.univ.filter (fun p : W × W => p.1 ∈ T ∧ p.2 ∈ T ∧ A' p.1 p.2) ∧
            Acyclic (fun u v => u ∈ T ∧ v ∈ T ∧ A' u v ∧ (u, v) ∉ F) ∧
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
           Acyclic (fun u v => A' u v ∧ (u, v) ∉ F')) ∧
          4 * F'.card ≤ (Finset.univ.filter (fun p : W × W =>
            p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card := by
        by_contra hnone
        have hfail' : ∀ F' : Finset (W × W),
            (F' ⊆ Finset.univ.filter (fun p : W × W => A' p.1 p.2) ∧
             Acyclic (fun u v => A' u v ∧ (u, v) ∉ F')) →
            (Finset.univ.filter (fun p : W × W =>
              p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card < 4 * F'.card := by
          intro F' hF'
          by_contra hle
          exact hnone ⟨F', hF', Nat.le_of_not_lt hle⟩
        exact no_minimal_counterexample A' hirr' h2' h3' h4' hsub' hfail'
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

end Directed

end CssFourFreeAux

theorem Conjectures.CaccettaHaggkvist.CssFourFreeHalfBound : (by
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
    ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 → ¬ Cycle A 4 →
      ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A) := by
  classical
  intro V _ _
  dsimp only
  intro A hirr h2 h3 h4
  rcases CssFourFreeAux.sub_four_free A hirr h2 h3 h4 Finset.univ with
    ⟨F, hF_sub, hF_acyc, hF_card⟩
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro p hp; simpa using hF_sub hp
  · intro v m hm ⟨f, hf0, hfm, hf⟩
    exact hF_acyc v m hm ⟨f, hf0, hfm, fun i hi => ⟨Finset.mem_univ _, Finset.mem_univ _, hf i hi⟩⟩
  · simpa using hF_card
