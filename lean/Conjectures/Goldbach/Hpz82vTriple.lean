import Mathlib

theorem Conjectures.Goldbach.Hpz82vTriple : (by
  classical
  exact
    ∀ e : ℕ, let U := Finset.Icc 1 (2*e+3)
    ((∀ D ⊆ U, D.card ≤ e →
      ∃ S ⊆ U \ D, S.card = 3 ∧ S.sum id = 3*(e+2)) ↔ Even e)) := by
  classical
  have hcomb : ∀ (k : ℕ) (P M : Finset ℕ), 1 ≤ k →
      P ⊆ Finset.Icc 1 (2 * k + 1) → M ⊆ Finset.Icc 1 (2 * k + 1) →
      2 * k + 3 ≤ P.card + M.card →
      (∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x + y ∈ M) ∨
      (∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ x + y ∈ P) := by
    intro k P M hk hPsub hMsub hcard
    let N : ℕ := 2 * k + 1
    have hP_pos : 0 < P.card := by
      have hMle : M.card ≤ N := by
        calc M.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hMsub
          _ = N := by simp [N]
      dsimp only [N] at hMle; omega
    have hM_pos : 0 < M.card := by
      have hPle : P.card ≤ N := by
        calc P.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hPsub
          _ = N := by simp [N]
      dsimp only [N] at hPle; omega
    have hstep : ∀ (X Y : Finset ℕ),
        X ⊆ Finset.Icc 1 N → Y ⊆ Finset.Icc 1 N →
        2 * k + 3 ≤ X.card + Y.card →
        ∀ (hXne : X.Nonempty) (hYne : Y.Nonempty),
        X.min' hXne ≤ Y.min' hYne →
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ∉ Y) →
        let d := X.min' hXne
        let A := ((X.erase d).filter (fun x => d + x ≤ N)).image (fun x => d + x)
        1 ≤ d ∧ d ≤ k ∧
        X.card + Y.card = N + 2 ∧
        Finset.Icc (N - d + 1) N ⊆ X ∧
        A ∪ Y = Finset.Icc d N ∧
        d ∈ Y ∧
        Y.min' hYne = d := by
      intro X Y hXsub hYsub hXY hXne hYne hle hno d A
      have hd_mem : d ∈ X := Finset.min'_mem X hXne
      have hd_ge1 : 1 ≤ d := (Finset.mem_Icc.mp (hXsub hd_mem)).1
      have hX_lb : ∀ x ∈ X, d ≤ x := fun x hx => Finset.min'_le X x hx
      have hY_lb : ∀ y ∈ Y, d ≤ y := fun y hy => le_trans hle (Finset.min'_le Y y hy)
      have hd_le_k : d ≤ k := by
        by_contra hgt
        have hX_hi : X ⊆ Finset.Icc (k + 1) N := fun x hx =>
          Finset.mem_Icc.mpr ⟨by have := hX_lb x hx; omega, (Finset.mem_Icc.mp (hXsub hx)).2⟩
        have hY_hi : Y ⊆ Finset.Icc (k + 1) N := fun y hy =>
          Finset.mem_Icc.mpr ⟨by have := hY_lb y hy; omega, (Finset.mem_Icc.mp (hYsub hy)).2⟩
        have hcX : X.card ≤ k + 1 := by
          calc X.card ≤ (Finset.Icc (k + 1) N).card := Finset.card_le_card hX_hi
            _ = k + 1 := by simp [N]; omega
        have hcY : Y.card ≤ k + 1 := by
          calc Y.card ≤ (Finset.Icc (k + 1) N).card := Finset.card_le_card hY_hi
            _ = k + 1 := by simp [N]; omega
        omega
      have hAY_disj : Disjoint A Y := by
        rw [Finset.disjoint_left]
        intro z hzA hzY
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at hzA
        rcases hzA with ⟨x, ⟨⟨hx_ne, hxX⟩, _⟩, rfl⟩
        exact hno d hd_mem x hxX (Ne.symm hx_ne) hzY
      have hA_sub : A ⊆ Finset.Icc d N := by
        intro z hz
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at hz
        rcases hz with ⟨x, ⟨⟨_, hxX⟩, hsum⟩, rfl⟩
        have := hX_lb x hxX
        exact Finset.mem_Icc.mpr ⟨by omega, hsum⟩
      have hY_sub' : Y ⊆ Finset.Icc d N := fun y hy =>
        Finset.mem_Icc.mpr ⟨hY_lb y hy, (Finset.mem_Icc.mp (hYsub hy)).2⟩
      have hAU_sub : A ∪ Y ⊆ Finset.Icc d N := Finset.union_subset hA_sub hY_sub'
      have hAU_le : A.card + Y.card ≤ N - d + 1 := by
        calc A.card + Y.card = (A ∪ Y).card := (Finset.card_union_of_disjoint hAY_disj).symm
          _ ≤ (Finset.Icc d N).card := Finset.card_le_card hAU_sub
          _ = N - d + 1 := by simp [N]; omega
      let tail := (X.erase d).filter (fun x => ¬ (d + x ≤ N))
      let head := (X.erase d).filter (fun x => d + x ≤ N)
      have hA_card : A.card = head.card := Finset.card_image_of_injective _ (fun _ _ h => by omega)
      have hsplit : head.card + tail.card = X.card - 1 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hd_mem]
      have htail_sub : tail ⊆ Finset.Icc (N - d + 1) N := by
        intro x hx
        simp only [tail, Finset.mem_filter, Finset.mem_erase] at hx
        have := (Finset.mem_Icc.mp (hXsub hx.1.2)).2
        exact Finset.mem_Icc.mpr ⟨by omega, this⟩
      have htail_le : tail.card ≤ d := by
        calc tail.card ≤ (Finset.Icc (N - d + 1) N).card := Finset.card_le_card htail_sub
          _ = d := by simp [N]; omega
      have hXY_eq : X.card + Y.card = N + 2 := by
        dsimp only [N] at hAU_le hsplit htail_le ⊢
        omega
      have htail_eq : tail.card = d := by
        dsimp only [N] at hAU_le hsplit htail_le hXY_eq ⊢
        omega
      have htail_full : tail = Finset.Icc (N - d + 1) N :=
        Finset.eq_of_subset_of_card_le htail_sub (by simp [N] at htail_eq ⊢; omega)
      have hIcc_sub_X : Finset.Icc (N - d + 1) N ⊆ X := by
        intro x hx
        rw [← htail_full] at hx
        simp only [tail, Finset.mem_filter, Finset.mem_erase] at hx
        exact hx.1.2
      have hAU_eq_card : (A ∪ Y).card = (Finset.Icc d N).card := by
        rw [Finset.card_union_of_disjoint hAY_disj]
        simp only [Nat.card_Icc]
        dsimp only [N] at hAU_le hsplit htail_le hXY_eq ⊢
        omega
      have hAU_eq : A ∪ Y = Finset.Icc d N :=
        Finset.eq_of_subset_of_card_le hAU_sub (le_of_eq hAU_eq_card.symm)
      have hd_not_A : d ∉ A := by
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
        rintro ⟨x, ⟨⟨hxne, hxX⟩, _⟩, hsum⟩
        have := hX_lb x hxX
        omega
      have hd_in_Y : d ∈ Y := by
        have hmem : d ∈ A ∪ Y := by rw [hAU_eq]; exact Finset.mem_Icc.mpr ⟨le_refl d, by omega⟩
        exact (Finset.mem_union.mp hmem).resolve_left hd_not_A
      have hYmin : Y.min' hYne = d :=
        le_antisymm (Finset.min'_le Y d hd_in_Y) hle
      exact ⟨hd_ge1, hd_le_k, hXY_eq, hIcc_sub_X, hAU_eq, hd_in_Y, hYmin⟩
    by_contra hno
    push Not at hno
    rcases hno with ⟨hnoP, hnoM⟩
    have hPne : P.Nonempty := Finset.card_pos.mp hP_pos
    have hMne : M.Nonempty := Finset.card_pos.mp hM_pos
    have hcore : ∀ (X Y : Finset ℕ),
        X ⊆ Finset.Icc 1 N → Y ⊆ Finset.Icc 1 N →
        2 * k + 3 ≤ X.card + Y.card →
        ∀ (hXne : X.Nonempty) (hYne : Y.Nonempty),
        X.min' hXne ≤ Y.min' hYne →
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ∉ Y) →
        (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x + y ∉ X) →
        False := by
      intro X Y hXsub hYsub hXY hXne hYne hle hnoX hnoY
      obtain ⟨hd1, hdk, _, htailX, hAU, hdY, hYmin⟩ :=
        hstep X Y hXsub hYsub hXY hXne hYne hle hnoX
      set d := X.min' hXne
      set A := ((X.erase d).filter (fun x => d + x ≤ N)).image (fun x => d + x)
      set B := ((Y.erase d).filter (fun y => d + y ≤ N)).image (fun y => d + y)
      have hle' : Y.min' hYne ≤ X.min' hXne := le_of_eq hYmin
      obtain ⟨_, _, _, htailY, hBU, _, _⟩ :=
        hstep Y X hYsub hXsub (by omega) hYne hXne hle' hnoY
      rw [hYmin] at hBU
      have hX_lb : ∀ x ∈ X, d ≤ x := fun x hx => Finset.min'_le X x hx
      have hY_lb : ∀ y ∈ Y, d ≤ y := fun y hy => by rw [← hYmin]; exact Finset.min'_le Y y hy
      have hbandX : ∀ t : ℕ, d ≤ t → t ≤ 2 * d → t ∈ X := by
        intro t ht1 ht2
        have ht_mem : t ∈ B ∪ X := by rw [hBU]; exact Finset.mem_Icc.mpr ⟨ht1, by dsimp only [N]; omega⟩
        rcases Finset.mem_union.mp ht_mem with htB | htX
        · exfalso
          simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at htB
          rcases htB with ⟨y, ⟨⟨hyne, hyY⟩, _⟩, hsum⟩
          have := hY_lb y hyY
          omega
        · exact htX
      have hbandY : ∀ t : ℕ, d ≤ t → t ≤ 2 * d → t ∈ Y := by
        intro t ht1 ht2
        have ht_mem : t ∈ A ∪ Y := by rw [hAU]; exact Finset.mem_Icc.mpr ⟨ht1, by dsimp only [N]; omega⟩
        rcases Finset.mem_union.mp ht_mem with htA | htY
        · exfalso
          simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at htA
          rcases htA with ⟨x, ⟨⟨hxne, hxX⟩, _⟩, hsum⟩
          have := hX_lb x hxX
          omega
        · exact htY
      by_cases hd_eq1 : d = 1
      · have hpar : ∀ t : ℕ, 1 ≤ t → t ≤ N → (Even t → t ∈ X ∧ t ∈ Y) ∧ (Odd t → 3 ≤ t → t ∉ X ∧ t ∉ Y) := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            intro ht1 htN
            constructor
            · intro hev
              by_cases ht2 : t = 2
              · subst ht2
                exact ⟨hbandX 2 (by omega) (by omega), hbandY 2 (by omega) (by omega)⟩
              · have ht4 : 4 ≤ t := by rcases hev with ⟨m, hm⟩; omega
                have hprev_odd : Odd (t - 1) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
                obtain ⟨hnpX, hnpY⟩ := (ih (t - 1) (by omega) (by omega) (by omega)).2 hprev_odd (by omega)
                have hmemA : t ∈ A ∪ Y := by rw [hAU]; exact Finset.mem_Icc.mpr ⟨by omega, htN⟩
                have htY : t ∈ Y := (Finset.mem_union.mp hmemA).resolve_left fun htA => by
                  simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at htA
                  rcases htA with ⟨x, ⟨⟨_, hxX⟩, _⟩, hsum⟩
                  exact hnpX (by rwa [show t - 1 = x by omega])
                have hmemB : t ∈ B ∪ X := by rw [hBU]; exact Finset.mem_Icc.mpr ⟨by omega, htN⟩
                have htX : t ∈ X := (Finset.mem_union.mp hmemB).resolve_left fun htB => by
                  simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at htB
                  rcases htB with ⟨y, ⟨⟨_, hyY⟩, _⟩, hsum⟩
                  exact hnpY (by rwa [show t - 1 = y by omega])
                exact ⟨htX, htY⟩
            · intro hodd ht3
              have hprev_ev : Even (t - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
              obtain ⟨hpX, hpY⟩ := (ih (t - 1) (by omega) (by omega) (by omega)).1 hprev_ev
              have h1X : 1 ∈ X := hbandX 1 (by omega) (by omega)
              have h1Y : 1 ∈ Y := hbandY 1 (by omega) (by omega)
              constructor
              · intro htX
                exact hnoY 1 h1Y (t - 1) hpY (by omega) (by rwa [show 1 + (t - 1) = t by omega])
              · intro htY
                exact hnoX 1 h1X (t - 1) hpX (by omega) (by rwa [show 1 + (t - 1) = t by omega])
        have hN_in_X : N ∈ X := htailX (Finset.mem_Icc.mpr ⟨by omega, le_refl N⟩)
        exact ((hpar N (by dsimp only [N]; omega) (le_refl N)).2 ⟨k, rfl⟩ (by dsimp only [N]; omega)).1 hN_in_X
      · have hd2 : 2 ≤ d := by omega
        by_cases h3d : 3 * d + 1 ≤ N
        · have h2d1_not_X : 2 * d + 1 ∉ X := fun hx =>
            hnoY d hdY (d + 1) (hbandY (d + 1) (by omega) (by omega)) (by omega)
              (by rwa [show d + (d + 1) = 2 * d + 1 by omega])
          have h3d1_not_Y : 3 * d + 1 ∉ Y := fun hy =>
            hnoX (d + 1) (hbandX (d + 1) (by omega) (by omega)) (2 * d)
              (hbandX (2 * d) (by omega) (by omega)) (by omega)
              (by rwa [show (d + 1) + 2 * d = 3 * d + 1 by omega])
          have h3d1_mem : 3 * d + 1 ∈ A ∪ Y := by
            rw [hAU]; exact Finset.mem_Icc.mpr ⟨by omega, h3d⟩
          have h3d1_A : 3 * d + 1 ∈ A := (Finset.mem_union.mp h3d1_mem).resolve_right h3d1_not_Y
          simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at h3d1_A
          rcases h3d1_A with ⟨x, ⟨⟨_, hxX⟩, _⟩, hsum⟩
          exact h2d1_not_X (by rwa [show 2 * d + 1 = x by omega])
        · have hxX : d + 1 ∈ X := hbandX (d + 1) (by omega) (by omega)
          have hyX : N - d - 1 ∈ X := hbandX (N - d - 1) (by dsimp only [N]; omega) (by dsimp only [N]; omega)
          have hNY : N ∈ Y := htailY (Finset.mem_Icc.mpr ⟨by omega, le_refl N⟩)
          exact hnoX (d + 1) hxX (N - d - 1) hyX (by dsimp only [N]; omega)
            (by rwa [show (d + 1) + (N - d - 1) = N by dsimp only [N]; omega])
    rcases le_or_gt (P.min' hPne) (M.min' hMne) with hle | hgt
    · exact hcore P M hPsub hMsub hcard hPne hMne hle hnoP hnoM
    · exact hcore M P hMsub hPsub (by omega) hMne hPne (le_of_lt hgt) hnoM hnoP
  intro e U
  constructor
  · intro hall
    by_contra hnot
    have hodd : Odd e := Nat.not_even_iff_odd.mp hnot
    rcases hodd with ⟨k, hk⟩
    let D : Finset ℕ := Finset.Icc (k + 3) (3 * k + 3)
    have hDsub : D ⊆ U := fun x hx => by
      simp only [D, U, Finset.mem_Icc] at hx ⊢
      omega
    have hDcard : D.card ≤ e := by
      simp only [D, Nat.card_Icc]
      omega
    obtain ⟨S, hSsub, hScard, hSsum⟩ := hall D hDsub hDcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
    have ha : a ∈ U \ D := hSsub (by simp)
    have hb : b ∈ U \ D := hSsub (by simp)
    have hc : c ∈ U \ D := hSsub (by simp)
    simp only [Finset.mem_sdiff, U, D, Finset.mem_Icc] at ha hb hc
    have hsum : a + b + c = 3 * (e + 2) := by
      have h1 : ({a, b, c} : Finset ℕ).sum id = a + (b + c) := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
        rfl
      omega
    have hlo_or_hi : ∀ x : ℕ, 1 ≤ x ∧ x ≤ 2 * e + 3 → ¬ (k + 3 ≤ x ∧ x ≤ 3 * k + 3) →
        x ≤ k + 2 ∨ 3 * k + 4 ≤ x := by omega
    have ha' := hlo_or_hi a ha.1 ha.2
    have hb' := hlo_or_hi b hb.1 hb.2
    have hc' := hlo_or_hi c hc.1 hc.2
    rcases ha' with haL | haH <;> rcases hb' with hbL | hbH <;> rcases hc' with hcL | hcH <;> omega
  · rintro ⟨k, hk⟩ D hDsub hDcard
    have he : e = 2 * k := by omega
    subst he
    by_cases hk0 : k = 0
    · subst hk0
      have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨{1, 2, 3}, ?_, by decide, by decide⟩
      intro x hx
      simp only [hD0, Finset.sdiff_empty, U, Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · have hk1 : 1 ≤ k := by omega
      let R : Finset ℕ := U \ D
      have hRcard : 2 * k + 3 ≤ R.card := by
        have h1 : R.card = U.card - D.card := Finset.card_sdiff_of_subset hDsub
        have h2 : U.card = 4 * k + 3 := by simp [U]; omega
        omega
      let P : Finset ℕ := (Finset.Icc 1 (2 * k + 1)).filter (fun x => (2 * k + 2 + x) ∈ R)
      let M : Finset ℕ := (Finset.Icc 1 (2 * k + 1)).filter (fun x => (2 * k + 2 - x) ∈ R)
      have hPM_sum : P.card + M.card + (if (2 * k + 2) ∈ R then 1 else 0) = R.card := by
        let Rhi := R.filter (fun z => 2 * k + 2 < z)
        let Rlo := R.filter (fun z => z < 2 * k + 2)
        have hP_eq : P.card = Rhi.card := by
          have himg : P.image (fun x => 2 * k + 2 + x) = Rhi := by
            ext z
            simp only [P, Rhi, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨x, ⟨⟨hx1, hx2⟩, hzR⟩, rfl⟩
              exact ⟨hzR, by omega⟩
            · rintro ⟨hzR, hgt⟩
              have hzU : z ∈ U := (Finset.mem_sdiff.mp hzR).1
              simp only [U, Finset.mem_Icc] at hzU
              exact ⟨z - (2 * k + 2), ⟨⟨by omega, by omega⟩, by rwa [show 2 * k + 2 + (z - (2 * k + 2)) = z by omega]⟩, by omega⟩
          rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
        have hM_eq : M.card = Rlo.card := by
          have himg : M.image (fun x => 2 * k + 2 - x) = Rlo := by
            ext z
            simp only [M, Rlo, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨x, ⟨⟨hx1, hx2⟩, hzR⟩, rfl⟩
              exact ⟨hzR, by omega⟩
            · rintro ⟨hzR, hlt⟩
              have hzU : z ∈ U := (Finset.mem_sdiff.mp hzR).1
              simp only [U, Finset.mem_Icc] at hzU
              exact ⟨2 * k + 2 - z, ⟨⟨by omega, by omega⟩, by rwa [show 2 * k + 2 - (2 * k + 2 - z) = z by omega]⟩, by omega⟩
          rw [← himg, Finset.card_image_of_injOn]
          intro a ha b hb h
          dsimp only at h
          simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_Icc] at ha hb
          omega
        rw [hP_eq, hM_eq]
        have hsplit1 : Rhi.card + (R.filter (fun z => ¬ (2 * k + 2 < z))).card = R.card :=
          Finset.card_filter_add_card_filter_not _
        have hsplit2 : (R.filter (fun z => ¬ (2 * k + 2 < z))).card =
            Rlo.card + (if 2 * k + 2 ∈ R then 1 else 0) := by
          by_cases hmid : 2 * k + 2 ∈ R
          · simp only [hmid, ite_true]
            have heq : R.filter (fun z => ¬ (2 * k + 2 < z)) = insert (2 * k + 2) Rlo := by
              ext z
              simp only [Rlo, Finset.mem_filter, Finset.mem_insert]
              constructor
              · intro ⟨hzR, hle⟩
                by_cases hz : z = 2 * k + 2
                · left; exact hz
                · right; exact ⟨hzR, by omega⟩
              · rintro (rfl | ⟨hzR, hlt⟩)
                · exact ⟨hmid, by omega⟩
                · exact ⟨hzR, by omega⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [Rlo])]
          · simp only [hmid, ite_false, add_zero]
            congr 1
            ext z
            simp only [Rlo, Finset.mem_filter]
            constructor
            · intro ⟨hzR, hle⟩
              exact ⟨hzR, by by_contra hge; exact hmid (by rwa [show 2 * k + 2 = z by omega])⟩
            · intro ⟨hzR, hlt⟩
              exact ⟨hzR, by omega⟩
        omega
      by_cases hmid : 2 * k + 2 ∈ R
      · have hPM_ge : 2 * k + 2 ≤ P.card + M.card := by
          simp only [hmid, ite_true] at hPM_sum; omega
        have hnot_disj : ¬ Disjoint P M := by
          intro hdisj
          have hle : P.card + M.card ≤ (Finset.Icc 1 (2 * k + 1)).card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          simp only [Nat.card_Icc] at hle
          omega
        obtain ⟨x, hxP, hxM⟩ := Finset.not_disjoint_iff.mp hnot_disj
        simp only [P, M, Finset.mem_filter, Finset.mem_Icc] at hxP hxM
        refine ⟨{2 * k + 2 - x, 2 * k + 2, 2 * k + 2 + x}, ?_, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hxM.2
          · exact hmid
          · exact hxP.2
        · rw [Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_singleton]
        · rw [Finset.sum_insert (by simp; omega),
              Finset.sum_insert (by simp; omega),
              Finset.sum_singleton]
          dsimp only [id]; omega
      · have hPM_ge : 2 * k + 3 ≤ P.card + M.card := by
          simp only [hmid, ite_false, add_zero] at hPM_sum; omega
        have hcomb_res := hcomb k P M hk1 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hPM_ge
        rcases hcomb_res with ⟨x, hxP, y, hyP, hxy, hsumM⟩ | ⟨x, hxM, y, hyM, hxy, hsumP⟩
        · simp only [P, M, Finset.mem_filter, Finset.mem_Icc] at hxP hyP hsumM
          refine ⟨{2 * k + 2 - (x + y), 2 * k + 2 + x, 2 * k + 2 + y}, ?_, ?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hsumM.2
            · exact hxP.2
            · exact hyP.2
          · rw [Finset.card_insert_of_notMem (by simp; omega),
                Finset.card_insert_of_notMem (by simp; omega),
                Finset.card_singleton]
          · rw [Finset.sum_insert (by simp; omega),
                Finset.sum_insert (by simp; omega),
                Finset.sum_singleton]
            dsimp only [id]; omega
        · simp only [P, M, Finset.mem_filter, Finset.mem_Icc] at hxM hyM hsumP
          refine ⟨{2 * k + 2 - x, 2 * k + 2 - y, 2 * k + 2 + (x + y)}, ?_, ?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hxM.2
            · exact hyM.2
            · exact hsumP.2
          · rw [Finset.card_insert_of_notMem (by simp; omega),
                Finset.card_insert_of_notMem (by simp; omega),
                Finset.card_singleton]
          · rw [Finset.sum_insert (by simp; omega),
                Finset.sum_insert (by simp; omega),
                Finset.sum_singleton]
            dsimp only [id]; omega
