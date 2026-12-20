import Mathlib

theorem Conjectures.Goldbach.Hpz80vOffset : (by
  classical
  exact
    ∀ (n b q : ℕ) (x : ℕ → ℕ), 0 < q → (∀ i < n, x i ≤ q) →
      (∑ i ∈ Finset.range n, x i) ≤ q*b →
      ∃ C : Fin q → Finset ℕ,
        (∀ a, C a ⊆ Finset.range n ∧ (C a).card ≤ b) ∧
        ∀ l r : ℕ, l ≤ r → r ≤ n →
          (Finset.univ.filter fun a : Fin q =>
            ¬ Disjoint (C a) (Finset.Ico l r)).card =
          min q (∑ i ∈ Finset.Ico l r, x i)) := by
  classical
  intro n b q x hq hxly htotal
  let P : ℕ → ℕ := fun i => ∑ t ∈ Finset.range i, x t
  have hP0 : P 0 = 0 := by simp [P]
  have hPsucc : ∀ i, P (i+1) = P i + x i := by
    intro i
    simp [P, Finset.sum_range_succ]
  have hPmono : ∀ i j, i ≤ j → P i ≤ P j := by
    intro i j hij
    dsimp only [P]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_subset_range.mpr hij
    · intro t _ _; exact Nat.zero_le _
  have hPadd : ∀ l r, l ≤ r → P r = P l + ∑ i ∈ Finset.Ico l r, x i := by
    intro l r hlr
    induction r, hlr using Nat.le_induction with
    | base => simp [Finset.Ico_self]
    | succ r hlr ih =>
      have hIco : Finset.Ico l (r+1) = insert r (Finset.Ico l r) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), hPsucc r, ih]
      omega
  let C : Fin q → Finset ℕ := fun a =>
    (Finset.range n).filter (fun i =>
      ∃ k ∈ Finset.range (x i), (P i + k) % q = a.val)
  have hmemC : ∀ a i, i ∈ C a ↔ i < n ∧
      ∃ k ∈ Finset.range (x i), (P i + k) % q = a.val := by
    intro a i
    simp only [C, Finset.mem_filter, Finset.mem_range]
  have hex_block : ∀ l r, l ≤ r → ∀ m, P l ≤ m → m < P r →
      ∃ i, l ≤ i ∧ i < r ∧ P i ≤ m ∧ m < P (i+1) := by
    intro l r hlr m hml hmr
    let I := (Finset.Ico l (r+1)).filter (fun i => P i ≤ m)
    have hIne : I.Nonempty := by
      refine ⟨l, ?_⟩
      simp only [I, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨le_rfl, Nat.lt_succ_of_le hlr⟩, hml⟩
    rcases Finset.exists_max_image I (fun i => i) hIne with ⟨i, hiI, himax⟩
    have hi := (Finset.mem_filter.mp hiI)
    rcases hi with ⟨hiIco, hPim⟩
    have hiIco' := Finset.mem_Ico.mp hiIco
    have hir : i < r := by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hiIco'.2) with h | h
      · exact h
      · exfalso; subst i; omega
    refine ⟨i, hiIco'.1, hir, hPim, ?_⟩
    by_contra hnot
    have hle : P (i+1) ≤ m := le_of_not_gt hnot
    have hmem : i+1 ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hle⟩
    have hlemax := himax (i+1) hmem
    omega
  have hmod_interval_card : ∀ start w,
      ((Finset.Ico start (start+w)).image (fun m => m % q)).card = min q w := by
    intro start w
    rcases le_total w q with hwq | hqw
    · have hinj : Set.InjOn (fun m => m % q) (Finset.Ico start (start+w) : Set ℕ) := by
        intro a ha b hb hEq
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
        have hmod : a ≡ b [MOD q] := hEq
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exfalso
          have hdvd : q ∣ b - a := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
          have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
          have hltq : b - a < q := by omega
          exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hltq)
        · exact heq
        · exfalso
          have hmod2 : b ≡ a [MOD q] := hmod.symm
          have hdvd : q ∣ a - b := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmod2
          have hpos : 0 < a - b := Nat.sub_pos_of_lt hgt
          have hltq : a - b < q := by omega
          exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hltq)
      rw [Finset.card_image_of_injOn hinj]
      rw [Nat.min_comm, Nat.min_eq_left hwq]
      rw [Nat.card_Ico]
      omega
    · have hsub : (Finset.Ico start (start+w)).image (fun m => m % q) ⊆ Finset.range q := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
      have hsup : Finset.range q ⊆ (Finset.Ico start (start+w)).image (fun m => m % q) := by
        intro r hr
        have hrq : r < q := Finset.mem_range.mp hr
        let m0 := start % q
        let delta := (r + q - m0) % q
        have hdelta_lt : delta < q := Nat.mod_lt _ hq
        have hnd : (start + delta) % q = r := by
          have hstart_eq : start ≡ m0 [MOD q] :=
            (Nat.mod_mod start q).symm
          have hd : delta ≡ r + q - m0 [MOD q] := by
            simpa [delta] using Nat.mod_modEq (r + q - m0) q
          have hadd := hstart_eq.add hd
          have hm0lt : m0 < q := Nat.mod_lt start hq
          have hmd : m0 + (r + q - m0) = r + q := by omega
          have hrq_mod : r + q ≡ r [MOD q] := by
            rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_of_lt hrq, Nat.mod_self, add_zero,
              Nat.mod_eq_of_lt hrq]
          have hres : start + delta ≡ r [MOD q] :=
            hadd.trans (by rw [hmd]; exact hrq_mod)
          rw [Nat.ModEq, Nat.mod_eq_of_lt hrq] at hres
          exact hres
        refine Finset.mem_image.mpr ⟨start + delta, ?_, hnd⟩
        simp only [Finset.mem_Ico]
        have hdw : delta < w := lt_of_lt_of_le hdelta_lt hqw
        exact ⟨by omega, by omega⟩
      have heq : (Finset.Ico start (start+w)).image (fun m => m % q) = Finset.range q :=
        Finset.Subset.antisymm hsub hsup
      rw [heq, Finset.card_range, Nat.min_eq_left hqw]
  have hTcard : ∀ l r, l ≤ r → r ≤ n →
      (Finset.univ.filter fun a : Fin q =>
        ¬ Disjoint (C a) (Finset.Ico l r)).card =
      ((Finset.Ico (P l) (P r)).image (fun m => m % q)).card := by
    intro l r hlr hrn
    apply Finset.card_bij (fun a _ => a.val)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [Finset.not_disjoint_iff] at ha
      rcases ha with ⟨i, hiC, hir⟩
      rw [hmemC] at hiC
      rcases hiC with ⟨hin, k, hk, hmod⟩
      rcases Finset.mem_Ico.mp hir with ⟨hli, hir'⟩
      have hki : k < x i := Finset.mem_range.mp hk
      have hP1 : P i + k < P (i+1) := by
        rw [hPsucc i]; omega
      have hP2 : P (i+1) ≤ P r := hPmono (i+1) r (by omega)
      have hP_l : P l ≤ P i := hPmono l i hli
      exact Finset.mem_image.mpr ⟨P i + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hmod⟩
    · intro a1 _ a2 _ hEq
      exact Fin.ext hEq
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      have hmq : m % q < q := Nat.mod_lt _ hq
      let a : Fin q := ⟨m % q, hmq⟩
      have hP_l : P l ≤ m := (Finset.mem_Ico.mp hm).1
      have hP_r : m < P r := (Finset.mem_Ico.mp hm).2
      rcases hex_block l r hlr m hP_l hP_r with ⟨i, hli, hir, hPmi, hPnext⟩
      have hltn : i < n := lt_of_lt_of_le hir hrn
      have hklt : m - P i < x i := by
        have := hPsucc i
        omega
      have hmk : P i + (m - P i) = m := by omega
      have hiC : i ∈ C a := by
        rw [hmemC]
        refine ⟨hltn, m - P i, Finset.mem_range.mpr hklt, ?_⟩
        rw [hmk]
      have hiI : i ∈ Finset.Ico l r := Finset.mem_Ico.mpr ⟨hli, hir⟩
      have haT : a ∈ Finset.univ.filter (fun a : Fin q =>
          ¬ Disjoint (C a) (Finset.Ico l r)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.not_disjoint_iff]
        exact ⟨i, hiC, hiI⟩
      refine ⟨a, haT, ?_⟩
      rfl
  have hCcard : ∀ a, (C a).card ≤ b := by
    intro a
    have hchoose : ∀ i, i ∈ C a → ∃ k, k ∈ Finset.range (x i) ∧
        (P i + k) % q = a.val := by
      intro i hi
      rcases (hmemC a i).mp hi with ⟨_, k, hk, hmod⟩
      exact ⟨k, hk, hmod⟩
    let g : ℕ → ℕ := fun i =>
      if hi : i ∈ C a then
        (P i + Classical.choose (hchoose i hi)) / q
      else 0
    have hinj : Set.InjOn g (C a : Set ℕ) := by
      intro i1 hi1 i2 hi2 hEq
      simp only [Finset.mem_coe] at hi1 hi2
      dsimp only [g] at hEq
      rw [dif_pos hi1, dif_pos hi2] at hEq
      let k1 := Classical.choose (hchoose i1 hi1)
      let k2 := Classical.choose (hchoose i2 hi2)
      have hk1 := Classical.choose_spec (hchoose i1 hi1)
      have hk2 := Classical.choose_spec (hchoose i2 hi2)
      have hmod1 : (P i1 + k1) % q = a.val := hk1.2
      have hmod2 : (P i2 + k2) % q = a.val := hk2.2
      have hm_eq : P i1 + k1 = P i2 + k2 := by
        calc P i1 + k1 = q * ((P i1 + k1) / q) + (P i1 + k1) % q :=
              (Nat.div_add_mod (P i1 + k1) q).symm
          _ = q * ((P i2 + k2) / q) + (P i2 + k2) % q := by rw [hEq, hmod2, hmod1]
          _ = P i2 + k2 := Nat.div_add_mod (P i2 + k2) q
      have hi1n : i1 < n := ((hmemC a i1).mp hi1).1
      have hi2n : i2 < n := ((hmemC a i2).mp hi2).1
      rcases lt_trichotomy i1 i2 with hlt | heq | hgt
      · exfalso
        have hk1' : k1 < x i1 := Finset.mem_range.mp hk1.1
        have hPsucc1 := hPsucc i1
        have hP1 : P i1 + k1 < P (i1+1) := by omega
        have hPle : P (i1+1) ≤ P i2 := hPmono (i1+1) i2 (by omega)
        omega
      · exact heq
      · exfalso
        have hk2' : k2 < x i2 := Finset.mem_range.mp hk2.1
        have hPsucc2 := hPsucc i2
        have hP2 : P i2 + k2 < P (i2+1) := by omega
        have hPle : P (i2+1) ≤ P i1 := hPmono (i2+1) i1 (by omega)
        omega
    have hmap_sub : (C a).image g ⊆ Finset.range b := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      dsimp only [g]
      rw [dif_pos hi]
      let k := Classical.choose (hchoose i hi)
      have hk := Classical.choose_spec (hchoose i hi)
      have hklt : k < x i := Finset.mem_range.mp hk.1
      have hin : i < n := ((hmemC a i).mp hi).1
      have hxi : x i ≤ q := hxly i hin
      have hP1 : P i + k < P (i+1) := by rw [hPsucc i]; omega
      have hPtot : P n = ∑ t ∈ Finset.range n, x t := rfl
      have hPle : P (i+1) ≤ P n := hPmono (i+1) n (by omega)
      have hmlt : P i + k < q * b := lt_of_lt_of_le hP1 (le_trans hPle (by
        rw [hPtot]; exact htotal))
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by
        simpa [k, Nat.mul_comm] using hmlt))
    have hcard_img : ((C a).image g).card = (C a).card :=
      Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card hmap_sub
    rw [hcard_img, Finset.card_range] at hle
    exact hle
  refine ⟨C, ?_, ?_⟩
  · intro a
    exact ⟨Finset.filter_subset _ _, hCcard a⟩
  · intro l r hlr hrn
    rw [hTcard l r hlr hrn]
    have hsum_eq : P r = P l + ∑ i ∈ Finset.Ico l r, x i := hPadd l r hlr
    have hIco : Finset.Ico (P l) (P r) =
        Finset.Ico (P l) (P l + ∑ i ∈ Finset.Ico l r, x i) := by rw [hsum_eq]
    rw [hIco]
    exact hmod_interval_card (P l) (∑ i ∈ Finset.Ico l r, x i)
