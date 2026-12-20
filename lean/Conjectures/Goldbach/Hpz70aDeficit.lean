import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
theorem Conjectures.Goldbach.Hpz70aDeficit : (by
  classical
  exact
    ∀ (n : ℕ) (A : Fin n → Finset ℕ) (d : Fin n → ℕ),
      let E := fun S : Finset (Fin n) => (∑ i ∈ S, d i) - (S.biUnion A).card
      ∃ (F : Fin n → Finset ℕ) (T : Finset (Fin n)),
        (∀ i, F i ⊆ A i ∧ (F i).card ≤ d i) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        (∑ i, (d i - (F i).card)) = E T ∧ ∀ S, E S ≤ E T) := by
  classical
  intro n A d
  dsimp only
  let E : Finset (Fin n) → ℕ := fun S => (∑ i ∈ S, d i) - (S.biUnion A).card
  let M : ℕ := (Finset.univ : Finset (Finset (Fin n))).sup E
  have hM_le : ∀ S : Finset (Fin n), E S ≤ M := by
    intro S
    exact Finset.le_sup (f := E) (Finset.mem_univ S)
  have hUnivNE : (Finset.univ : Finset (Finset (Fin n))).Nonempty :=
    ⟨∅, Finset.mem_univ _⟩
  obtain ⟨T0, hT0mem, hT0eq⟩ :=
    Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Finset (Fin n)))) hUnivNE E
  have hMT0 : E T0 = M := hT0eq.symm
  let Clone := Σ i : Fin n, Fin (d i)
  let Dummy : Finset (ℕ ⊕ Fin M) :=
    (Finset.univ : Finset (Fin M)).image Sum.inr
  let allowed : Clone → Finset (ℕ ⊕ Fin M) := fun c =>
    (A c.1).image Sum.inl ∪ Dummy
  have hclone_filter_card : ∀ S : Finset (Fin n),
      (Finset.univ.filter (fun c : Clone => c.1 ∈ S)).card = ∑ i ∈ S, d i := by
    intro S
    have hset : (Finset.univ.filter (fun c : Clone => c.1 ∈ S)) =
        S.sigma (fun i => (Finset.univ : Finset (Fin (d i)))) := by
      apply Finset.ext
      intro c
      rcases c with ⟨i, k⟩
      rw [Finset.mem_filter, Finset.mem_sigma]
      simp
    rw [hset, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_univ, Fintype.card_fin]
  have hDummy_card : Dummy.card = M := by
    dsimp only [Dummy]
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro a b h
      exact Sum.inr.inj h
  have hdisj_inl : ∀ (S : Finset ℕ),
      Disjoint (S.image Sum.inl) Dummy := by
    intro S
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨j, hj, h⟩
    exact Sum.inr_ne_inl h
  have hHall : ∀ s : Finset Clone, s.card ≤ (s.biUnion allowed).card := by
    intro s
    let S : Finset (Fin n) := s.image Sigma.fst
    have hs_le_sum : s.card ≤ ∑ i ∈ S, d i := by
      have hsub : s ⊆ Finset.univ.filter (fun c : Clone => c.1 ∈ S) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
      calc
        s.card ≤ (Finset.univ.filter (fun c : Clone => c.1 ∈ S)).card :=
          Finset.card_le_card hsub
        _ = ∑ i ∈ S, d i := hclone_filter_card S
    have hE_bound : ∑ i ∈ S, d i ≤ (S.biUnion A).card + M := by
      have h := hM_le S
      dsimp only [E] at h
      omega
    by_cases hs : s.Nonempty
    · have hunion_eq : s.biUnion allowed = (S.biUnion A).image Sum.inl ∪ Dummy := by
        apply Finset.ext
        intro z
        constructor
        · intro hz
          rw [Finset.mem_biUnion] at hz
          rcases hz with ⟨c, hc, hzc⟩
          simp only [allowed, Finset.mem_union, Finset.mem_image] at hzc
          rcases hzc with ⟨x, hx, rfl⟩ | hzD
          · apply Finset.mem_union_left
            apply Finset.mem_image.mpr
            refine ⟨x, ?_, rfl⟩
            exact Finset.mem_biUnion.mpr
              ⟨c.1, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hx⟩
          · exact Finset.mem_union_right _ hzD
        · intro hz
          rw [Finset.mem_union, Finset.mem_image] at hz
          rcases hz with ⟨x, hx, rfl⟩ | hzD
          · rw [Finset.mem_biUnion] at hx
            rcases hx with ⟨i, hiS, hxi⟩
            rw [Finset.mem_image] at hiS
            rcases hiS with ⟨c, hc, rfl⟩
            rw [Finset.mem_biUnion]
            refine ⟨c, hc, ?_⟩
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxi, rfl⟩)
          · rcases hs with ⟨c0, hc0⟩
            rw [Finset.mem_biUnion]
            exact ⟨c0, hc0, Finset.mem_union_right _ hzD⟩
      have hdisj : Disjoint ((S.biUnion A).image Sum.inl) Dummy :=
        hdisj_inl (S.biUnion A)
      have hcard_union : ((S.biUnion A).image Sum.inl ∪ Dummy).card =
          (S.biUnion A).card + M := by
        rw [Finset.card_union_of_disjoint hdisj]
        rw [Finset.card_image_of_injective _ (by intro a b h; exact Sum.inl.inj h),
          hDummy_card]
      rw [hunion_eq, hcard_union]
      exact le_trans hs_le_sum hE_bound
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      rw [hs]
      simp
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective allowed).mp hHall
  let leftValue : ℕ ⊕ Fin M → ℕ := fun z =>
    match z with
    | Sum.inl x => x
    | Sum.inr _ => 0
  let LeftClones : Finset Clone :=
    Finset.univ.filter (fun c : Clone => ∃ x : ℕ, f c = Sum.inl x)
  let Li : Fin n → Finset Clone := fun i =>
    LeftClones.filter (fun c : Clone => c.1 = i)
  let F : Fin n → Finset ℕ := fun i =>
    (Li i).image (fun c : Clone => leftValue (f c))
  let RightClones : Finset Clone :=
    Finset.univ.filter (fun c : Clone => ¬ ∃ x : ℕ, f c = Sum.inl x)
  have hnotDummy : ∀ x : ℕ, Sum.inl x ∉ Dummy := by
    intro x hx
    have h := hdisj_inl ({x} : Finset ℕ)
    rw [Finset.disjoint_left] at h
    exact h (by simp) hx
  have hF_sub : ∀ i, F i ⊆ A i := by
    intro i x hx
    dsimp only [F] at hx
    rcases Finset.mem_image.mp hx with ⟨c, hc, hxc⟩
    have hci : c.1 = i := (Finset.mem_filter.mp hc).2
    have hcL : c ∈ LeftClones := (Finset.mem_filter.mp hc).1
    rcases (Finset.mem_filter.mp hcL).2 with ⟨y, hy⟩
    have hmem := hf_mem c
    simp only [allowed, Finset.mem_union] at hmem
    have hyA : y ∈ A c.1 := by
      rcases hmem with hleftmem | hdummy
      · rcases Finset.mem_image.mp hleftmem with ⟨z, hz, hzy⟩
        have hzy' : z = y := Sum.inl.inj (hzy.trans hy)
        simpa [hzy'] using hz
      · have hD : Sum.inl y ∈ Dummy := by simpa [hy] using hdummy
        exact False.elim (hnotDummy y hD)
    have hxy : x = y := by
      rw [← hxc, hy]
    simpa [hxy, hci] using hyA
  have hFcard_eq : ∀ i, (F i).card = (Li i).card := by
    intro i
    dsimp only [F]
    apply Finset.card_image_of_injOn
    intro c hc d hd hval
    have hcL : c ∈ LeftClones := (Finset.mem_filter.mp hc).1
    have hdL : d ∈ LeftClones := (Finset.mem_filter.mp hd).1
    rcases (Finset.mem_filter.mp hcL).2 with ⟨x, hx⟩
    rcases (Finset.mem_filter.mp hdL).2 with ⟨y, hy⟩
    have hxy : x = y := by
      simpa [hx, hy, leftValue] using hval
    apply hf_inj
    rw [hx, hy, hxy]
  have hLi_sub : ∀ i, Li i ⊆ Finset.univ.filter (fun c : Clone => c.1 = i) := by
    intro i c hc
    have hci : c.1 = i := (Finset.mem_filter.mp hc).2
    simp [hci]
  have hSi_card : ∀ i, (Finset.univ.filter (fun c : Clone => c.1 = i)).card = d i := by
    intro i
    have h := hclone_filter_card ({i} : Finset (Fin n))
    simpa using h
  have hF_card_le : ∀ i, (F i).card ≤ d i := by
    intro i
    calc
      (F i).card = (Li i).card := hFcard_eq i
      _ ≤ (Finset.univ.filter (fun c : Clone => c.1 = i)).card :=
        Finset.card_le_card (hLi_sub i)
      _ = d i := hSi_card i
  have hF_disj : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    dsimp only [F] at hxi hxj
    rcases Finset.mem_image.mp hxi with ⟨c, hc, hxc⟩
    rcases Finset.mem_image.mp hxj with ⟨d, hd, hxd⟩
    have hci : c.1 = i := (Finset.mem_filter.mp hc).2
    have hdj : d.1 = j := (Finset.mem_filter.mp hd).2
    have hcL : c ∈ LeftClones := (Finset.mem_filter.mp hc).1
    have hdL : d ∈ LeftClones := (Finset.mem_filter.mp hd).1
    rcases (Finset.mem_filter.mp hcL).2 with ⟨x1, hx1⟩
    rcases (Finset.mem_filter.mp hdL).2 with ⟨x2, hx2⟩
    have hval : leftValue (f c) = leftValue (f d) := hxc.trans hxd.symm
    have hx12 : x1 = x2 := by
      simpa [hx1, hx2, leftValue] using hval
    have hfcd : f c = f d := by rw [hx1, hx2, hx12]
    have hcd : c = d := hf_inj hfcd
    have : i = j := by rw [← hci, ← hdj, hcd]
    exact hij this
  have hLeft_sum : LeftClones.card = ∑ i, (F i).card := by
    have hfiber := Finset.card_eq_sum_card_fiberwise
      (f := fun c : Clone => c.1) (s := LeftClones)
      (t := (Finset.univ : Finset (Fin n)))
      (by intro c hc; exact Finset.mem_univ _)
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro i hi
    have hli : LeftClones.filter (fun c : Clone => c.1 = i) = Li i := rfl
    rw [hli]
    exact (hFcard_eq i).symm
  have hRight_le_M : RightClones.card ≤ M := by
    have hsubset : RightClones.image f ⊆ Dummy := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
      have hcnot : ¬ ∃ x : ℕ, f c = Sum.inl x := (Finset.mem_filter.mp hc).2
      have hmem := hf_mem c
      simp only [allowed, Finset.mem_union] at hmem
      rcases hmem with hleftmem | hdummy
      · rcases Finset.mem_image.mp hleftmem with ⟨x, hx, hfx⟩
        exact False.elim (hcnot ⟨x, hfx.symm⟩)
      · exact hdummy
    calc
      RightClones.card = (RightClones.image f).card :=
        (Finset.card_image_of_injOn (by intro a ha b hb h; exact hf_inj h)).symm
      _ ≤ Dummy.card := Finset.card_le_card hsubset
      _ = M := hDummy_card
  have hRight_eq_M : RightClones.card = M := by
    apply le_antisymm hRight_le_M
    by_cases hM0 : M = 0
    · rw [hM0]
      exact Nat.zero_le _
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      let Tclones : Finset Clone :=
        Finset.univ.filter (fun c : Clone => c.1 ∈ T0)
      have hTclones_card : Tclones.card = ∑ i ∈ T0, d i := hclone_filter_card T0
      have hTsum : ∑ i ∈ T0, d i = (T0.biUnion A).card + M := by
        have h := hMT0
        dsimp only [E] at h
        omega
      let Uimg : Finset (ℕ ⊕ Fin M) := (T0.biUnion A).image Sum.inl
      have hsubset : Tclones.image f ⊆ Uimg ∪ Dummy := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
        have hcT : c.1 ∈ T0 := (Finset.mem_filter.mp hc).2
        have hmem := hf_mem c
        simp only [allowed, Finset.mem_union] at hmem
        rcases hmem with hleftmem | hdummy
        · rcases Finset.mem_image.mp hleftmem with ⟨x, hx, hfx⟩
          rw [← hfx]
          apply Finset.mem_union_left
          apply Finset.mem_image.mpr
          refine ⟨x, ?_, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨c.1, hcT, hx⟩
        · exact Finset.mem_union_right _ hdummy
      have himg_card : (Tclones.image f).card = Tclones.card :=
        Finset.card_image_of_injOn (by intro a ha b hb h; exact hf_inj h)
      have hUcard : Uimg.card = (T0.biUnion A).card := by
        dsimp only [Uimg]
        exact Finset.card_image_of_injective _ (by intro a b h; exact Sum.inl.inj h)
      have htarget_card : (Uimg ∪ Dummy).card = (T0.biUnion A).card + M := by
        rw [Finset.card_union_of_disjoint (hdisj_inl (T0.biUnion A)), hUcard, hDummy_card]
      have himg_eq_target : Tclones.image f = Uimg ∪ Dummy := by
        apply Finset.eq_of_subset_of_card_le hsubset
        rw [himg_card, hTclones_card, hTsum, htarget_card]
      have hDummy_sub : Dummy ⊆ RightClones.image f := by
        intro z hz
        have hzT : z ∈ Uimg ∪ Dummy := Finset.mem_union_right _ hz
        rw [← himg_eq_target] at hzT
        rcases Finset.mem_image.mp hzT with ⟨c, hc, rfl⟩
        have hcnot : ¬ ∃ x : ℕ, f c = Sum.inl x := by
          intro hleft
          rcases hleft with ⟨x, hx⟩
          have hD : Sum.inl x ∈ Dummy := by rw [← hx]; exact hz
          rcases Finset.mem_image.mp hD with ⟨j, hj, h⟩
          exact Sum.inr_ne_inl h
        have hcR : c ∈ RightClones := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hcnot⟩
        exact Finset.mem_image.mpr ⟨c, hcR, rfl⟩
      calc
        M = Dummy.card := hDummy_card.symm
        _ ≤ (RightClones.image f).card := Finset.card_le_card hDummy_sub
        _ ≤ RightClones.card := Finset.card_image_le
  have hD_univ : (Finset.univ : Finset Clone).card = ∑ i, d i := by
    rw [Finset.card_univ, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.card_fin]
  have hpart : LeftClones.card + RightClones.card =
      (Finset.univ : Finset Clone).card := by
    simpa only [LeftClones, RightClones] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset Clone))
        (p := fun c : Clone => ∃ x : ℕ, f c = Sum.inl x)
  have hDef : ∑ i, (d i - (F i).card) = RightClones.card := by
    have htsub := Finset.sum_tsub_distrib
      (s := (Finset.univ : Finset (Fin n))) (f := d)
      (g := fun i => (F i).card) (by intro i hi; exact hF_card_le i)
    rw [htsub, ← hD_univ, ← hLeft_sum]
    have hpart' : (Finset.univ : Finset Clone).card =
        LeftClones.card + RightClones.card := hpart.symm
    rw [hpart']
    omega
  have hDef_final : ∑ i, (d i - (F i).card) = E T0 := by
    rw [hDef, hRight_eq_M, hMT0]
  refine ⟨F, T0, ?_, ?_, hDef_final, ?_⟩
  · intro i
    exact ⟨hF_sub i, hF_card_le i⟩
  · exact hF_disj
  · intro S
    have h := hM_le S
    have h' : E S ≤ E T0 := by rwa [← hMT0] at h
    exact h'
