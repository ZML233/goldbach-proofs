import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
private lemma mod_injOn_Ico {q : ℕ} {a b : ℕ} (hsub : b - a ≤ q) :
    Set.InjOn (fun t => t % q) ↑(Finset.Ico a b) := by
  intro x hx y hy hmod
  have hx' := Finset.mem_Ico.mp hx
  have hy' := Finset.mem_Ico.mp hy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have hmodEq : Nat.ModEq q x y := hmod
    have hdvd : q ∣ y - x := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmodEq
    have hpos : 0 < y - x := Nat.sub_pos_of_lt hlt
    have hle : q ≤ y - x := Nat.le_of_dvd hpos hdvd
    have hltq : y - x < q := by
      have hyb : y < b := hy'.2
      have hxa : a ≤ x := hx'.1
      omega
    omega
  · exact heq
  · have hmodEq : Nat.ModEq q y x := hmod.symm
    have hdvd : q ∣ x - y := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmodEq
    have hpos : 0 < x - y := Nat.sub_pos_of_lt hgt
    have hle : q ≤ x - y := Nat.le_of_dvd hpos hdvd
    have hltq : x - y < q := by
      have hxb : x < b := hx'.2
      have hya : a ≤ y := hy'.1
      omega
    omega

private lemma card_image_mod_Ico {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    ((Finset.Ico a b).image (fun t => t % q)).card = min q (b - a) := by
  classical
  by_cases hab : a < b
  · have hba : a ≤ b := le_of_lt hab
    have hcardIco : (Finset.Ico a b).card = b - a := Nat.card_Ico a b
    by_cases hSq : b - a ≤ q
    · have hinj : Set.InjOn (fun t => t % q) ↑(Finset.Ico a b) :=
        mod_injOn_Ico hSq
      rw [Finset.card_image_of_injOn hinj, hcardIco]
      exact (min_eq_right hSq).symm
    · have hqle : q ≤ b - a := le_of_lt (lt_of_not_ge hSq)
      have hle : a + q ≤ b := by omega
      have hsubq : (a + q) - a ≤ q := by omega
      have hinj : Set.InjOn (fun t => t % q) ↑(Finset.Ico a (a + q)) :=
        mod_injOn_Ico hsubq
      have himg_card : ((Finset.Ico a (a + q)).image (fun t => t % q)).card = q := by
        rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
        omega
      have himg_sub_range : (Finset.Ico a (a + q)).image (fun t => t % q) ⊆ Finset.range q := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt t hq)
      have himg_eq_range : (Finset.Ico a (a + q)).image (fun t => t % q) = Finset.range q := by
        apply Finset.eq_of_subset_of_card_le himg_sub_range
        rw [himg_card, Finset.card_range]
      have hsubIco : Finset.Ico a (a + q) ⊆ Finset.Ico a b := by
        intro t ht
        have ht' := Finset.mem_Ico.mp ht
        exact Finset.mem_Ico.mpr ⟨ht'.1, lt_of_lt_of_le ht'.2 hle⟩
      have hrange_sub : Finset.range q ⊆ (Finset.Ico a b).image (fun t => t % q) := by
        rw [← himg_eq_range]
        exact Finset.image_subset_image hsubIco
      have hsub_range : (Finset.Ico a b).image (fun t => t % q) ⊆ Finset.range q := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt t hq)
      have himg_eq : (Finset.Ico a b).image (fun t => t % q) = Finset.range q :=
        Finset.Subset.antisymm hsub_range hrange_sub
      rw [himg_eq, Finset.card_range]
      symm
      exact min_eq_left hqle
  · have hba : b ≤ a := le_of_not_gt hab

    have hIco : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (not_lt.mpr hba)
    have hzero : b - a = 0 := Nat.sub_eq_zero_of_le hba
    rw [hIco, hzero]
    simp

private lemma exists_color_sets (n q b : ℕ) (hq : 0 < q) (x : ℕ → ℕ)
    (hT : (∑ i ∈ Finset.range n, x i) ≤ q * b) :
    ∃ C : Fin q → Finset ℕ,
      (∀ a, C a ⊆ Finset.range n ∧ (C a).card ≤ b) ∧
      ∀ l r : ℕ, l ≤ r → r ≤ n →
        (Finset.univ.filter fun a : Fin q =>
          ¬ Disjoint (C a) (Finset.Ico l r)).card =
        min q (∑ i ∈ Finset.Ico l r, x i) := by
  classical
  let pref : ℕ → ℕ := fun i => ∑ k ∈ Finset.range i, x k
  have hpref_succ : ∀ i, pref (i + 1) = pref i + x i := by
    intro i
    dsimp only [pref]
    rw [Finset.sum_range_succ]
  have hpref_mono : ∀ {i j : ℕ}, i ≤ j → pref i ≤ pref j := by
    intro i j hij
    dsimp only [pref]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hij)
    · intro k hk hknot
      exact Nat.zero_le _
  let C : Fin q → Finset ℕ := fun a =>
    (Finset.range n).filter (fun i =>
      ∃ t ∈ Finset.Ico (pref i) (pref i + x i), t % q = (a : ℕ))
  have hC_subset : ∀ a, C a ⊆ Finset.range n := by
    intro a
    dsimp only [C]
    exact Finset.filter_subset _ _
  have hC_card : ∀ a, (C a).card ≤ b := by
    intro a
    let Copies : Finset ℕ :=
      (Finset.range (pref n)).filter (fun t => t % q = (a : ℕ))
    let g : ℕ → ℕ := fun i =>
      if hi : i ∈ C a then
        Classical.choose (Finset.mem_filter.mp hi).2
      else 0
    have hg_spec : ∀ (i : ℕ) (hi : i ∈ C a),
        g i ∈ Finset.Ico (pref i) (pref i + x i) ∧ g i % q = (a : ℕ) := by
      intro i hi
      have hgi : g i = Classical.choose (Finset.mem_filter.mp hi).2 := by
        dsimp only [g]
        rw [dite_eq_left hi]
      rw [hgi]
      exact Classical.choose_spec (Finset.mem_filter.mp hi).2
    have hg_mem : ∀ i ∈ C a, g i ∈ Copies := by
      intro i hi
      have hspec := hg_spec i hi
      have hi_range := (Finset.mem_filter.mp hi).1
      have hi_lt : i < n := Finset.mem_range.mp hi_range
      have hle : pref i + x i ≤ pref n := by
        have hsucc := hpref_succ i
        rw [← hsucc]
        exact hpref_mono (Nat.succ_le_of_lt hi_lt)
      have hlt : g i < pref n := lt_of_lt_of_le (Finset.mem_Ico.mp hspec.1).2 hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hspec.2⟩
    have hg_inj : Set.InjOn g ↑(C a) := by
      intro i hi j hj hEq
      have hspec_i := hg_spec i hi
      have hspec_j := hg_spec j hj
      have hlt_i : g i < pref (i + 1) := by
        have h := (Finset.mem_Ico.mp hspec_i.1).2
        rw [hpref_succ i]
        exact h
      have hge_j : pref j ≤ g j := (Finset.mem_Ico.mp hspec_j.1).1
      rcases lt_trichotomy i j with hij | hij | hij
      · have hle : pref (i + 1) ≤ pref j := hpref_mono (Nat.succ_le_of_lt hij)
        have hlt : g i < g j := lt_of_lt_of_le (lt_of_lt_of_le hlt_i hle) hge_j
        omega
      · exact hij
      · have hlt_j : g j < pref (j + 1) := by
          have h := (Finset.mem_Ico.mp hspec_j.1).2
          rw [hpref_succ j]
          exact h
        have hge_i : pref i ≤ g i := (Finset.mem_Ico.mp hspec_i.1).1
        have hle : pref (j + 1) ≤ pref i := hpref_mono (Nat.succ_le_of_lt hij)
        have hlt : g j < g i := lt_of_lt_of_le (lt_of_lt_of_le hlt_j hle) hge_i
        omega
    have hsubset_img : (C a).image g ⊆ Copies := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      exact hg_mem i hi
    have hCopies_bound : Copies.card ≤ b := by
      have hcopies_sub : Copies ⊆ (Finset.range b).image (fun k => q * k + (a : ℕ)) := by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        have htT : t < pref n := Finset.mem_range.mp ht'.1
        have htmod : t % q = (a : ℕ) := ht'.2
        have htT' : t < q * b := lt_of_lt_of_le htT hT
        let k := t / q
        have hdecomp : q * k + (a : ℕ) = t := by
          dsimp only [k]
          have h := Nat.div_add_mod t q
          rwa [htmod] at h
        have hk_lt : k < b := by
          have hqk_le : q * k ≤ t := by omega
          have hqk_lt : q * k < q * b := lt_of_le_of_lt hqk_le htT'
          exact (Nat.mul_lt_mul_left hq).mp hqk_lt
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hdecomp⟩
      calc
        Copies.card ≤ ((Finset.range b).image (fun k => q * k + (a : ℕ))).card :=
          Finset.card_le_card hcopies_sub
        _ ≤ (Finset.range b).card := Finset.card_image_le
        _ = b := Finset.card_range b
    calc
      (C a).card = ((C a).image g).card :=
        (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ Copies.card := Finset.card_le_card hsubset_img
      _ ≤ b := hCopies_bound
  have hpref_eq : ∀ {l r : ℕ}, l ≤ r →
      pref r = pref l + ∑ i ∈ Finset.Ico l r, x i := by
    intro l r hlr
    dsimp only [pref]
    calc
      ∑ k ∈ Finset.range r, x k = ∑ k ∈ Finset.range (l + (r - l)), x k := by
        rw [Nat.add_sub_of_le hlr]
      _ = ∑ k ∈ Finset.range l, x k + ∑ k ∈ Finset.range (r - l), x (l + k) :=
        Finset.sum_range_add x l (r - l)
      _ = ∑ k ∈ Finset.range l, x k + ∑ k ∈ Finset.Ico l r, x k := by
        rw [Finset.sum_Ico_eq_sum_range]
  have hblocks : ∀ {l r : ℕ}, l ≤ r →
      (Finset.Ico l r).biUnion (fun i => Finset.Ico (pref i) (pref i + x i)) =
        Finset.Ico (pref l) (pref r) := by
    intro l r hlr
    induction r, hlr using Nat.le_induction with
    | base => simp
    | succ r hlr ih =>
        have hIco_succ : Finset.Ico l (r + 1) = insert r (Finset.Ico l r) := by
          apply Finset.ext
          intro i
          rw [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hIco_succ, Finset.biUnion_insert, ih]
        have hblock : Finset.Ico (pref r) (pref r + x r) = Finset.Ico (pref r) (pref (r + 1)) := by
          rw [hpref_succ]
        rw [hblock, Finset.union_comm]
        exact Finset.Ico_union_Ico_eq_Ico (hpref_mono hlr) (hpref_mono (Nat.le_succ r))
  have hcolor_count : ∀ l r : ℕ, l ≤ r → r ≤ n →
      (Finset.univ.filter fun a : Fin q =>
        ¬ Disjoint (C a) (Finset.Ico l r)).card =
      min q (∑ i ∈ Finset.Ico l r, x i) := by
    intro l r hlr hrn
    let A : Finset (Fin q) :=
      Finset.univ.filter (fun a : Fin q => ¬ Disjoint (C a) (Finset.Ico l r))
    let R : Finset ℕ := (Finset.Ico (pref l) (pref r)).image (fun t => t % q)
    change A.card = min q (∑ i ∈ Finset.Ico l r, x i)
    have hA_image : A.image (fun a : Fin q => (a : ℕ)) = R := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨a, haA, hza⟩
        have hnot : ¬ Disjoint (C a) (Finset.Ico l r) := (Finset.mem_filter.mp haA).2
        rcases (Finset.not_disjoint_iff.mp hnot) with ⟨i, hiC, hiIco⟩
        have hiC' := Finset.mem_filter.mp hiC
        rcases hiC'.2 with ⟨t, htblock, htmod⟩
        have htUnion : t ∈ (Finset.Ico l r).biUnion
            (fun i => Finset.Ico (pref i) (pref i + x i)) :=
          Finset.mem_biUnion.mpr ⟨i, hiIco, htblock⟩
        have htrange : t ∈ Finset.Ico (pref l) (pref r) := by
          rwa [hblocks hlr] at htUnion
        refine Finset.mem_image.mpr ⟨t, htrange, ?_⟩
        rw [htmod, hza]
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨t, htRange, rfl⟩
        have htUnion : t ∈ (Finset.Ico l r).biUnion
            (fun i => Finset.Ico (pref i) (pref i + x i)) := by
          rwa [hblocks hlr]
        rcases Finset.mem_biUnion.mp htUnion with ⟨i, hiIco, htblock⟩
        let a : Fin q := ⟨t % q, Nat.mod_lt t hq⟩
        have hiC : i ∈ C a := by
          apply Finset.mem_filter.mpr
          refine ⟨?_, ?_⟩
          · exact Finset.mem_range.mpr
              (lt_of_lt_of_le (Finset.mem_Ico.mp hiIco).2 hrn)
          · exact ⟨t, htblock, rfl⟩
        have hnot : ¬ Disjoint (C a) (Finset.Ico l r) :=
          Finset.not_disjoint_iff.mpr ⟨i, hiC, hiIco⟩
        have haA : a ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        exact Finset.mem_image.mpr ⟨a, haA, rfl⟩
    have hA_card : A.card = R.card := by
      have himg_card : (A.image (fun a : Fin q => (a : ℕ))).card = A.card :=
        Finset.card_image_of_injective A Fin.val_injective
      rw [hA_image] at himg_card
      exact himg_card.symm
    have hR_card : R.card = min q (pref r - pref l) :=
      card_image_mod_Ico hq (pref l) (pref r)
    have hS : pref r - pref l = ∑ i ∈ Finset.Ico l r, x i := by
      rw [hpref_eq hlr]
      exact Nat.add_sub_cancel_left _ _
    calc
      A.card = R.card := hA_card
      _ = min q (pref r - pref l) := hR_card
      _ = min q (∑ i ∈ Finset.Ico l r, x i) := by rw [hS]
  exact ⟨C, fun a => ⟨hC_subset a, hC_card a⟩, hcolor_count⟩

theorem Conjectures.Goldbach.Hpz80vMiss : (by
  classical
  exact
    ∀ (d n q : ℕ) (b : Fin d → ℕ) (x : Fin d → ℕ → ℕ),
      0 < d → 0 < q → (∀ j, ∀ i < n, x j i ≤ q) →
      (∀ j, (∑ i ∈ Finset.range n, x j i) ≤ q*b j) →
      ∃ C : Fin d → Fin q → Finset ℕ,
        (∀ j a, C j a ⊆ Finset.range n ∧ (C j a).card ≤ b j) ∧
        ∀ l r : Fin d → ℕ, (∀ j, l j ≤ r j ∧ r j ≤ n) →
          (Finset.univ.filter fun f : Fin d → Fin q =>
            ∀ j, Disjoint (C j (f j)) (Finset.Ico (l j) (r j))).card =
          ∏ j, (q - ∑ i ∈ Finset.Ico (l j) (r j), x j i)) := by
  classical
  intro d n q b x hd hq hxi hT
  let C : Fin d → Fin q → Finset ℕ := fun j =>
    Classical.choose (exists_color_sets n q (b j) hq (x j) (hT j))
  have hC_props : ∀ j,
      (∀ a, C j a ⊆ Finset.range n ∧ (C j a).card ≤ b j) ∧
      ∀ l r : ℕ, l ≤ r → r ≤ n →
        (Finset.univ.filter fun a : Fin q =>
          ¬ Disjoint (C j a) (Finset.Ico l r)).card =
        min q (∑ i ∈ Finset.Ico l r, x j i) := by
    intro j
    exact Classical.choose_spec (exists_color_sets n q (b j) hq (x j) (hT j))
  refine ⟨C, ?_, ?_⟩
  · intro j a
    exact (hC_props j).1 a
  · intro l r hlr
    let B : Fin d → Finset (Fin q) := fun j =>
      Finset.univ.filter fun a : Fin q => Disjoint (C j a) (Finset.Ico (l j) (r j))
    have hB_card : ∀ j, (B j).card = q - ∑ i ∈ Finset.Ico (l j) (r j), x j i := by
      intro j
      let S : ℕ := ∑ i ∈ Finset.Ico (l j) (r j), x j i
      let N : Finset (Fin q) :=
        Finset.univ.filter fun a : Fin q => ¬ Disjoint (C j a) (Finset.Ico (l j) (r j))
      have hNcard : N.card = min q S := by
        exact (hC_props j).2 (l j) (r j) (hlr j).1 (hlr j).2
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin q)))
        (p := fun a : Fin q => ¬ Disjoint (C j a) (Finset.Ico (l j) (r j)))
      have hnotnot : (Finset.univ.filter fun a : Fin q =>
          ¬ ¬ Disjoint (C j a) (Finset.Ico (l j) (r j))) = B j := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
        exact not_not
      have hsum : N.card + (B j).card = q := by
        rw [← hnotnot]
        simpa [N, Finset.card_univ, Fintype.card_fin] using hpart
      have hqmin : q - min q S = q - S := by
        by_cases hSq : S ≤ q
        · rw [min_eq_right hSq]
        · have hqS : q ≤ S := le_of_lt (lt_of_not_ge hSq)
          rw [min_eq_left hqS, Nat.sub_self]
          exact (Nat.sub_eq_zero_of_le hqS).symm
      have hBq : (B j).card = q - N.card := by omega
      rw [hBq, hNcard, hqmin]
    have hcard : (Finset.univ.filter fun f : Fin d → Fin q =>
        ∀ j, Disjoint (C j (f j)) (Finset.Ico (l j) (r j))).card =
        (Fintype.piFinset B).card := by
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, B]
    rw [hcard, Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro j hj
    exact hB_card j
