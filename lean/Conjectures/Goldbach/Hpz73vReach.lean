import Mathlib.Tactic

theorem Conjectures.Goldbach.Hpz73vReach : (by
  classical
  exact
    ∀ (I M : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℕ) (r : ℕ)
        (R : ℕ → Finset ℕ),
      M ⊆ I → Set.InjOn f M → (∀ i ∈ M, f i ∈ A i) →
      R 0 = I \ M → (∀ j, R (j+1) = (I \ M) ∪
        M.filter (fun i => f i ∈ (R j).biUnion A)) →
      (((R r).biUnion A \ M.image f).Nonempty ↔
        (∃ x ∈ I \ M, ∃ g : ℕ → ℕ, Set.InjOn g (insert x M) ∧
          (∀ i ∈ insert x M, g i ∈ A i) ∧ (M.filter (fun i => g i ≠ f i)).card ≤ r))) := by
  classical
  intro I M A f r R hMI hinj hfA hR0 hRstep
  let U : Finset ℕ := I \ M
  have hR0U : R 0 = U := by
    simpa only [U] using hR0
  have hRstepU : ∀ j, R (j+1) = U ∪ M.filter (fun i => f i ∈ (R j).biUnion A) := by
    intro j
    simpa only [U] using hRstep j
  have hR_sub_I : ∀ j, R j ⊆ I := by
    intro j
    induction j with
    | zero =>
        rw [hR0U]
        exact Finset.sdiff_subset
    | succ j ih =>
        rw [hRstepU j]
        intro i hi
        rcases Finset.mem_union.mp hi with hiU | hiM
        · exact (Finset.mem_sdiff.mp hiU).1
        · exact hMI (Finset.mem_filter.mp hiM).1
  have hRmono_step : ∀ j, R j ⊆ R (j+1) := by
    intro j i hi
    rw [hRstepU j]
    apply Finset.mem_union.mpr
    by_cases hiU : i ∈ U
    · exact Or.inl hiU
    · right
      have hiI : i ∈ I := hR_sub_I j hi
      have hiM : i ∈ M := by
        by_contra hiMnot
        exact hiU (Finset.mem_sdiff.mpr ⟨hiI, hiMnot⟩)
      apply Finset.mem_filter.mpr
      constructor
      · exact hiM
      · apply Finset.mem_biUnion.mpr
        refine ⟨i, hi, ?_⟩
        exact hfA i hiM
  have hRmono_le : ∀ {j k : ℕ}, j ≤ k → R j ⊆ R k := by
    intro j k hjk
    induction k with
    | zero =>
        have hjk0 : j = 0 := Nat.eq_zero_of_le_zero hjk
        subst hjk0
        exact subset_rfl
    | succ k ih =>
        by_cases hkj : j = k+1
        · subst hkj
          exact subset_rfl
        · have hjk' : j ≤ k := by omega
          exact (ih hjk').trans (hRmono_step k)
  have hU_sub_R : ∀ j, U ⊆ R j := by
    intro j
    rw [← hR0U]
    exact hRmono_le (Nat.zero_le j)
  have hsimplePath : ∀ j i, i ∈ R j → ∃ t ≤ j, ∃ p : ℕ → ℕ,
      p 0 ∈ U ∧ p t = i ∧
      (∀ s, 1 ≤ s → s ≤ t → p s ∈ M) ∧
      (∀ s, s < t → f (p (s+1)) ∈ A (p s)) ∧
      (∀ a ≤ t, ∀ b ≤ t, p a = p b → a = b) := by
    intro j
    induction j with
    | zero =>
        intro i hi
        rw [hR0U] at hi
        refine ⟨0, le_rfl, fun _ => i, hi, rfl, ?_, ?_, ?_⟩
        · intro s hs1 hs2; omega
        · intro s hs; omega
        · intro a ha b hb hab; omega
    | succ j ih =>
        intro i hi
        rw [hRstepU j] at hi
        rcases Finset.mem_union.mp hi with hiU | hiMf
        · refine ⟨0, Nat.zero_le _, fun _ => i, hiU, rfl, ?_, ?_, ?_⟩
          · intro s hs1 hs2; omega
          · intro s hs; omega
          · intro a ha b hb hab; omega
        · rcases Finset.mem_filter.mp hiMf with ⟨hiM, hfi⟩
          rcases Finset.mem_biUnion.mp hfi with ⟨u, huR, hfuA⟩
          rcases ih u huR with ⟨t, ht, p, hp0, hpt, hpM, hpedge, hpinj⟩
          by_cases hmem : ∃ s, s ≤ t ∧ p s = i
          · rcases hmem with ⟨s, hst, hps⟩
            refine ⟨s, by omega, p, hp0, hps, ?_, ?_, ?_⟩
            · intro r hr1 hrt
              exact hpM r hr1 (by omega)
            · intro r hrt
              exact hpedge r (by omega)
            · intro a ha b hb hab
              exact hpinj a (by omega) b (by omega) hab
          · let q : ℕ → ℕ := Function.update p (t+1) i
            refine ⟨t+1, by omega, q, ?_, ?_, ?_, ?_, ?_⟩
            · have h0 : (0:ℕ) ≠ t+1 := by omega
              dsimp only [q]
              rw [Function.update_of_ne h0]
              exact hp0
            · dsimp only [q]
              rw [Function.update_apply]
              simp
            · intro s hs1 hs2
              have hcases : s ≤ t ∨ s = t+1 := by omega
              rcases hcases with hsle | rfl
              · have hne : s ≠ t+1 := by omega
                dsimp only [q]
                rw [Function.update_of_ne hne]
                exact hpM s hs1 hsle
              · dsimp only [q]
                rw [Function.update_apply]
                simp [hiM]
            · intro s hs
              have hsle : s ≤ t := by omega
              rcases lt_or_eq_of_le hsle with hslt | hseq
              · have hne1 : s ≠ t+1 := by omega
                have hne2 : s+1 ≠ t+1 := by omega
                have hedge := hpedge s hslt
                dsimp only [q]
                rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                exact hedge
              · subst s
                have hne : t ≠ t+1 := by omega
                have hq_t : q t = u := by
                  dsimp only [q]
                  rw [Function.update_of_ne hne]
                  exact hpt
                have hq_t1 : q (t+1) = i := by
                  dsimp only [q]
                  rw [Function.update_apply]
                  simp
                rw [hq_t1, hq_t]
                exact hfuA
            · intro a ha b hb hab
              by_cases hat : a = t+1
              · subst hat
                by_cases hbt : b = t+1
                · subst hbt; rfl
                · exfalso
                  have hb_le : b ≤ t := by omega
                  have hb_ne : b ≠ t+1 := by omega
                  have hqa : q (t+1) = i := by
                    dsimp only [q]
                    rw [Function.update_apply]
                    simp
                  have hqb : q b = p b := by
                    dsimp only [q]
                    rw [Function.update_of_ne hb_ne]
                  rw [hqa, hqb] at hab
                  exact hmem ⟨b, hb_le, hab.symm⟩
              · by_cases hbt : b = t+1
                · subst hbt
                  exfalso
                  have ha_le : a ≤ t := by omega
                  have ha_ne : a ≠ t+1 := by omega
                  have hqa : q a = p a := by
                    dsimp only [q]
                    rw [Function.update_of_ne ha_ne]
                  have hqb : q (t+1) = i := by
                    dsimp only [q]
                    rw [Function.update_apply]
                    simp
                  rw [hqa, hqb] at hab
                  exact hmem ⟨a, ha_le, hab⟩
                · have ha_le : a ≤ t := by omega
                  have hb_le : b ≤ t := by omega
                  have ha_ne : a ≠ t+1 := by omega
                  have hb_ne : b ≠ t+1 := by omega
                  have hqa : q a = p a := by
                    dsimp only [q]
                    rw [Function.update_of_ne ha_ne]
                  have hqb : q b = p b := by
                    dsimp only [q]
                    rw [Function.update_of_ne hb_ne]
                  rw [hqa, hqb] at hab
                  exact hpinj a ha_le b hb_le hab
  constructor
  · intro hnon
    rcases hnon with ⟨y, hy⟩
    rw [Finset.mem_sdiff] at hy
    rcases hy with ⟨hy_bi, hy_free⟩
    rcases Finset.mem_biUnion.mp hy_bi with ⟨i, hiR, hyA⟩
    rcases hsimplePath r i hiR with ⟨t, ht, p, hp0, hpt, hpM, hpedge, hpinj⟩
    have hp0I : p 0 ∈ I \ M := by simpa only [U] using hp0
    have hp0_notM : p 0 ∉ M := (Finset.mem_sdiff.mp hp0I).2
    have hp_insert : ∀ s ≤ t, p s ∈ insert (p 0) M := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        exact Finset.mem_insert.mpr (Or.inl rfl)
      · exact Finset.mem_insert.mpr (Or.inr (hpM s (by omega) hs))
    let g : ℕ → ℕ := fun n =>
      if h : ∃ s, s < t ∧ p s = n then f (p (Classical.choose h + 1))
      else if p t = n then y else f n
    have hg_lt : ∀ s, s < t → g (p s) = f (p (s+1)) := by
      intro s hs
      have h : ∃ s', s' < t ∧ p s' = p s := ⟨s, hs, rfl⟩
      have hchoose := Classical.choose_spec h
      have hchoose_eq : Classical.choose h = s :=
        hpinj (Classical.choose h) (le_of_lt hchoose.1) s (le_of_lt hs) hchoose.2
      dsimp only [g]
      rw [dite_eq_left h, hchoose_eq]
    have hg_t : g (p t) = y := by
      have hnot : ¬ ∃ s, s < t ∧ p s = p t := by
        rintro ⟨s, hs, hps⟩
        have heq := hpinj s (le_of_lt hs) t le_rfl hps
        omega
      dsimp only [g]
      rw [dite_eq_right hnot]
      simp
    have hg_off : ∀ n, (∀ s ≤ t, p s ≠ n) → g n = f n := by
      intro n hn
      have hnot1 : ¬ ∃ s, s < t ∧ p s = n := by
        rintro ⟨s, hs, hps⟩
        exact hn s (le_of_lt hs) hps
      have hnot2 : p t ≠ n := hn t le_rfl
      dsimp only [g]
      rw [dite_eq_right hnot1]
      simp [hnot2]
    let P : Finset ℕ := Finset.image p (Finset.range (t+1))
    have hPmem : ∀ n, n ∈ P ↔ ∃ s ≤ t, p s = n := by
      intro n
      dsimp only [P]
      rw [Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hs), rfl⟩
    have hgA : ∀ a ∈ insert (p 0) M, g a ∈ A a := by
      intro a ha
      by_cases haP : a ∈ P
      · rcases (hPmem a).mp haP with ⟨s, hs, hps⟩
        by_cases hslt : s < t
        · rw [← hps, hg_lt s hslt]
          exact hpedge s hslt
        · have hst : s = t := by omega
          subst s
          rw [← hps, hg_t, hpt]
          exact hyA
      · have hnot : ∀ s ≤ t, p s ≠ a := by
          intro s hs hps
          exact haP ((hPmem a).mpr ⟨s, hs, hps⟩)
        have haM : a ∈ M := by
          rcases Finset.mem_insert.mp ha with ha0 | haM
          · subst ha0
            exact absurd ((hPmem (p 0)).mpr ⟨0, Nat.zero_le t, rfl⟩) haP
          · exact haM
        rw [hg_off a hnot]
        exact hfA a haM
    have hP0 : p 0 ∈ P := (hPmem (p 0)).mpr ⟨0, Nat.zero_le t, rfl⟩
    have hginj : Set.InjOn g (insert (p 0) M) := by
      intro a ha b hb hab
      have haF : a ∈ insert (p 0) M := by simpa using ha
      have hbF : b ∈ insert (p 0) M := by simpa using hb
      by_cases haP : a ∈ P
      · rcases (hPmem a).mp haP with ⟨s, hs, hps⟩
        by_cases hbP : b ∈ P
        · rcases (hPmem b).mp hbP with ⟨r, hr, hpr⟩
          by_cases hst : s = t
          · subst s
            by_cases hrt : r = t
            · subst r
              rw [← hps, ← hpr]
            · have hrlt : r < t := by omega
              rw [← hps, ← hpr, hg_t, hg_lt r hrlt] at hab
              have hr1M : p (r+1) ∈ M := hpM (r+1) (by omega) (by omega)
              exact absurd (Finset.mem_image.mpr ⟨p (r+1), hr1M, hab.symm⟩) hy_free
          · have hslt : s < t := by omega
            by_cases hrt : r = t
            · subst r
              rw [← hps, ← hpr, hg_t, hg_lt s hslt] at hab
              have hs1M : p (s+1) ∈ M := hpM (s+1) (by omega) (by omega)
              exact absurd (Finset.mem_image.mpr ⟨p (s+1), hs1M, hab⟩) hy_free
            · have hrlt : r < t := by omega
              rw [← hps, ← hpr, hg_lt s hslt, hg_lt r hrlt] at hab
              have hs1M : p (s+1) ∈ M := hpM (s+1) (by omega) (by omega)
              have hr1M : p (r+1) ∈ M := hpM (r+1) (by omega) (by omega)
              have hEq := hinj hs1M hr1M hab
              have hsr : s+1 = r+1 := hpinj (s+1) (by omega) (r+1) (by omega) hEq
              have hsr' : s = r := by omega
              subst s
              rw [← hps, ← hpr]
        · have hbM : b ∈ M := by
            rcases Finset.mem_insert.mp hbF with hb0 | hbM
            · subst hb0
              exact absurd hP0 hbP
            · exact hbM
          have hg_b : g b = f b := hg_off b (by
            intro r hr hpr
            exact hbP ((hPmem b).mpr ⟨r, hr, hpr⟩))
          rw [hg_b] at hab
          by_cases hst : s = t
          · subst s
            rw [← hps, hg_t] at hab
            exact absurd (Finset.mem_image.mpr ⟨b, hbM, hab.symm⟩) hy_free
          · have hslt : s < t := by omega
            rw [← hps, hg_lt s hslt] at hab
            have hs1M : p (s+1) ∈ M := hpM (s+1) (by omega) (by omega)
            have hEq := hinj hs1M hbM hab
            exact absurd ((hPmem b).mpr ⟨s+1, by omega, hEq⟩) hbP
      · have haM : a ∈ M := by
          rcases Finset.mem_insert.mp haF with ha0 | haM
          · subst ha0
            exact absurd hP0 haP
          · exact haM
        have hg_a : g a = f a := hg_off a (by
          intro r hr hpr
          exact haP ((hPmem a).mpr ⟨r, hr, hpr⟩))
        rw [hg_a] at hab
        by_cases hbP : b ∈ P
        · rcases (hPmem b).mp hbP with ⟨r, hr, hpr⟩
          by_cases hrt : r = t
          · subst r
            rw [← hpr, hg_t] at hab
            exact absurd (Finset.mem_image.mpr ⟨a, haM, hab⟩) hy_free
          · have hrlt : r < t := by omega
            rw [← hpr, hg_lt r hrlt] at hab
            have hr1M : p (r+1) ∈ M := hpM (r+1) (by omega) (by omega)
            have hEq := hinj haM hr1M hab
            exact absurd ((hPmem a).mpr ⟨r+1, by omega, hEq.symm⟩) haP
        · have hbM : b ∈ M := by
            rcases Finset.mem_insert.mp hbF with hb0 | hbM
            · subst hb0
              exact absurd hP0 hbP
            · exact hbM
          have hg_b : g b = f b := hg_off b (by
            intro r hr hpr
            exact hbP ((hPmem b).mpr ⟨r, hr, hpr⟩))
          rw [hg_b] at hab
          exact hinj haM hbM hab
    let Q : Finset ℕ := Finset.image (fun s => p (s+1)) (Finset.range t)
    have hQcard : Q.card = t := by
      dsimp only [Q]
      have hinjQ : Set.InjOn (fun s : ℕ => p (s+1)) (↑(Finset.range t) : Set ℕ) := by
        intro a ha b hb hab
        have ha' : a ∈ Finset.range t := by simpa using ha
        have hb' : b ∈ Finset.range t := by simpa using hb
        have ha_lt : a < t := Finset.mem_range.mp ha'
        have hb_lt : b < t := Finset.mem_range.mp hb'
        have hEq : a+1 = b+1 := hpinj (a+1) (by omega) (b+1) (by omega) hab
        omega
      rw [Finset.card_image_of_injOn hinjQ, Finset.card_range]
    have hset : M.filter (fun i => g i ≠ f i) = Q := by
      ext m
      constructor
      · intro hm
        rcases Finset.mem_filter.mp hm with ⟨hmM, hchg⟩
        by_cases hmP : m ∈ P
        · rcases (hPmem m).mp hmP with ⟨s, hs, hps⟩
          have hs0 : s ≠ 0 := by
            intro hs0
            have hm0 : m = p 0 := by rw [← hps, hs0]
            rw [hm0] at hmM
            exact hp0_notM hmM
          refine Finset.mem_image.mpr ⟨s-1, ?_, ?_⟩
          · rw [Finset.mem_range]
            omega
          · have hsub : s - 1 + 1 = s := by omega
            rw [hsub, hps]
        · have hnot : ∀ s ≤ t, p s ≠ m := by
            intro s hs hps
            exact hmP ((hPmem m).mpr ⟨s, hs, hps⟩)
          have hgm : g m = f m := hg_off m hnot
          exact absurd hgm hchg
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
        have hslt : s < t := Finset.mem_range.mp hs
        have hMt : p (s+1) ∈ M := hpM (s+1) (by omega) (by omega)
        apply Finset.mem_filter.mpr
        constructor
        · exact hMt
        · have hle : s+1 ≤ t := by omega
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hg := hg_lt (s+1) hlt
            intro hfg
            rw [hg] at hfg
            have hp1M : p (s+1) ∈ M := hMt
            have hp2M : p (s+2) ∈ M := hpM (s+2) (by omega) (by omega)
            have hEq := hinj hp2M hp1M hfg
            have hind := hpinj (s+2) (by omega) (s+1) (by omega) hEq
            omega
          · have hgt : g (p (s+1)) = y := by rw [heq]; exact hg_t
            intro hfg
            rw [hgt] at hfg
            exact hy_free (Finset.mem_image.mpr ⟨p (s+1), hMt, hfg.symm⟩)
    have hcard : (M.filter (fun i => g i ≠ f i)).card ≤ r := by
      rw [hset, hQcard]
      exact ht
    exact ⟨p 0, hp0I, g, hginj, hgA, hcard⟩
  · rintro ⟨x, hxI, g, hginj, hgA, hcard⟩
    let next : ℕ → ℕ := fun u =>
      if h : g u ∈ M.image f then Classical.choose (Finset.mem_image.mp h) else u
    let p : ℕ → ℕ := fun n => Nat.rec x (fun _ prev => next prev) n
    have hp0 : p 0 = x := rfl
    have hpsucc : ∀ n, p (n+1) = next (p n) := by
      intro n
      rfl
    have hp_next : ∀ n, g (p n) ∈ M.image f →
        p (n+1) ∈ M ∧ f (p (n+1)) = g (p n) := by
      intro n hn
      have hspec := Classical.choose_spec (Finset.mem_image.mp hn)
      constructor
      · rw [hpsucc n]
        dsimp only [next]
        rw [dite_eq_left hn]
        exact hspec.1
      · rw [hpsucc n]
        dsimp only [next]
        rw [dite_eq_left hn]
        exact hspec.2
    have hp_insert : ∀ n, p n ∈ insert x M := by
      intro n
      induction n with
      | zero =>
          rw [hp0]
          exact Finset.mem_insert.mpr (Or.inl rfl)
      | succ n ih =>
          rw [hpsucc n]
          by_cases hn : g (p n) ∈ M.image f
          · dsimp only [next]
            rw [dite_eq_left hn]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mp hn).choose_spec.1)
          · dsimp only [next]
            rw [dite_eq_right hn]
            exact ih
    have hp_insert_set : ∀ n, p n ∈ (insert x M : Set ℕ) := by
      intro n
      simpa using hp_insert n
    have hchain : ∀ n, (∀ s < n, g (p s) ∈ M.image f) →
        (∀ s, 1 ≤ s → s ≤ n → p s ∈ M) ∧
        (∀ s, 1 ≤ s → s ≤ n → g (p s) ≠ f (p s)) ∧
        (∀ a ≤ n, ∀ b ≤ n, p a = p b → a = b) := by
      intro n
      induction n with
      | zero =>
          intro hlt
          refine ⟨?_, ?_, ?_⟩
          · intro s hs1 hs2; omega
          · intro s hs1 hs2; omega
          · intro a ha b hb hab; omega
      | succ n ih =>
          intro hlt
          have hlt_n : ∀ s < n, g (p s) ∈ M.image f := by
            intro s hs
            exact hlt s (by omega)
          rcases ih hlt_n with ⟨hM, hCh, hInj⟩
          have hgn : g (p n) ∈ M.image f := hlt n (by omega)
          have hpn1 := hp_next n hgn
          have hnewM : p (n+1) ∈ M := hpn1.1
          have hx_notM : x ∉ M := (Finset.mem_sdiff.mp hxI).2
          have hnew_ne : ∀ s ≤ n, p (n+1) ≠ p s := by
            intro s hs hps
            by_cases hs0 : s = 0
            · have hpx : p (n+1) = x := by rw [hps, hs0, hp0]
              rw [hpx] at hnewM
              exact hx_notM hnewM
            · have hsm1_lt : s-1 < n := by omega
              have hspec_prev := hp_next (s-1) (hlt (s-1) (by omega))
              have hsub : s - 1 + 1 = s := by omega
              have hfs : f (p s) = g (p (s-1)) := by
                rw [← hsub]
                exact hspec_prev.2
              have heqg : g (p n) = g (p (s-1)) := by
                rw [← hpn1.2, hps, hfs]
              have hp_eq : p n = p (s-1) :=
                hginj (hp_insert_set n) (hp_insert_set (s-1)) heqg
              have hind : n = s-1 := hInj n le_rfl (s-1) (by omega) hp_eq
              omega
          have hnewInj : ∀ a ≤ n+1, ∀ b ≤ n+1, p a = p b → a = b := by
            intro a ha b hb hab
            by_cases han : a = n+1
            · subst a
              by_cases hbn : b = n+1
              · subst b
                rfl
              · exfalso
                exact hnew_ne b (by omega) hab
            · by_cases hbn : b = n+1
              · subst b
                exfalso
                exact hnew_ne a (by omega) hab.symm
              · exact hInj a (by omega) b (by omega) hab
          have hnewCh : g (p (n+1)) ≠ f (p (n+1)) := by
            intro hgf
            have heqg : g (p (n+1)) = g (p n) := by
              rw [hgf, hpn1.2]
            have hp_eq : p (n+1) = p n :=
              hginj (hp_insert_set (n+1)) (hp_insert_set n) heqg
            have hind := hnewInj (n+1) le_rfl n (by omega) hp_eq
            omega
          refine ⟨?_, ?_, hnewInj⟩
          · intro s hs1 hs2
            by_cases hs : s ≤ n
            · exact hM s hs1 hs
            · have hseq : s = n+1 := by omega
              subst s
              exact hnewM
          · intro s hs1 hs2
            by_cases hs : s ≤ n
            · exact hCh s hs1 hs
            · have hseq : s = n+1 := by omega
              subst s
              exact hnewCh
    have hfree_exists : ∃ t ≤ r, g (p t) ∉ M.image f := by
      by_contra hnot
      have hnot' : ∀ t, t ≤ r → g (p t) ∈ M.image f := by
        intro t ht
        by_contra hfree
        exact hnot ⟨t, ht, hfree⟩
      have hlt : ∀ s < r+1, g (p s) ∈ M.image f := by
        intro s hs
        exact hnot' s (by omega)
      rcases hchain (r+1) hlt with ⟨hM, hCh, hInj⟩
      let Q : Finset ℕ := Finset.image (fun n => p (n+1)) (Finset.range (r+1))
      have hQcard : Q.card = r+1 := by
        dsimp only [Q]
        have hinjQ : Set.InjOn (fun n : ℕ => p (n+1)) (↑(Finset.range (r+1)) : Set ℕ) := by
          intro a ha b hb hab
          have ha' : a ∈ Finset.range (r+1) := by simpa using ha
          have hb' : b ∈ Finset.range (r+1) := by simpa using hb
          have ha_lt : a < r+1 := Finset.mem_range.mp ha'
          have hb_lt : b < r+1 := Finset.mem_range.mp hb'
          have hEq : a+1 = b+1 := hInj (a+1) (by omega) (b+1) (by omega) hab
          omega
        rw [Finset.card_image_of_injOn hinjQ, Finset.card_range]
      have hQsub : Q ⊆ M.filter (fun i => g i ≠ f i) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hnlt : n < r+1 := Finset.mem_range.mp hn
        apply Finset.mem_filter.mpr
        constructor
        · exact hM (n+1) (by omega) (by omega)
        · exact hCh (n+1) (by omega) (by omega)
      have hle : Q.card ≤ (M.filter (fun i => g i ≠ f i)).card :=
        Finset.card_le_card hQsub
      rw [hQcard] at hle
      omega
    have hfree_ex : ∃ n, g (p n) ∉ M.image f := by
      rcases hfree_exists with ⟨t, ht, hfree⟩
      exact ⟨t, hfree⟩
    let t0 : ℕ := Nat.find hfree_ex
    have ht0_free : g (p t0) ∉ M.image f := Nat.find_spec hfree_ex
    have ht0_le_r : t0 ≤ r := by
      rcases hfree_exists with ⟨t, ht, hfree⟩
      have hle : t0 ≤ t := Nat.find_min' hfree_ex hfree
      omega
    have ht0_min : ∀ s < t0, g (p s) ∈ M.image f := by
      intro s hs
      by_contra hfree_s
      exact (Nat.find_min hfree_ex hs) hfree_s
    have hpR : ∀ n, (∀ s < n, g (p s) ∈ M.image f) → p n ∈ R n := by
      intro n
      induction n with
      | zero =>
          intro hlt
          rw [hR0U]
          rw [hp0]
          simpa only [U] using hxI
      | succ n ih =>
          intro hlt
          have hpnR : p n ∈ R n := ih (by
            intro s hs
            exact hlt s (by omega))
          have hgn : g (p n) ∈ M.image f := hlt n (by omega)
          have hpn1 := hp_next n hgn
          have hgA_n : g (p n) ∈ A (p n) := hgA (p n) (hp_insert n)
          rw [hRstepU n]
          apply Finset.mem_union.mpr
          right
          apply Finset.mem_filter.mpr
          constructor
          · exact hpn1.1
          · apply Finset.mem_biUnion.mpr
            refine ⟨p n, hpnR, ?_⟩
            rw [hpn1.2]
            exact hgA_n
    have hptR : p t0 ∈ R t0 := hpR t0 ht0_min
    have hptRr : p t0 ∈ R r := hRmono_le ht0_le_r hptR
    refine ⟨g (p t0), ?_⟩
    rw [Finset.mem_sdiff]
    constructor
    · apply Finset.mem_biUnion.mpr
      refine ⟨p t0, hptRr, ?_⟩
      exact hgA (p t0) (hp_insert t0)
    · exact ht0_free
