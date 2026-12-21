import Mathlib

private theorem hpz_zero_sum (d : ℕ → ℤ) (T : Finset ℕ) (lo hi : ℤ) (n : ℕ)
    (hlo : lo < 0) (hhi : 0 ≤ hi) (hn : hi - lo ≤ n)
    (hb : ∀ i ∈ T, lo ≤ d i ∧ d i ≤ hi) (hnz : ∀ i ∈ T, d i ≠ 0)
    (hsum : ∑ i ∈ T, d i = 0) (hcard : n < T.card) :
    ∃ T' : Finset ℕ, T' ⊆ T ∧ 0 < T'.card ∧ T'.card ≤ n ∧ ∑ i ∈ T', d i = 0 := by
  have chain : ∀ j, j ≤ T.card → ∃ f : ℕ → Finset ℕ,
      (∀ i, i ≤ j → f i ⊆ T ∧ (f i).card = i ∧ lo < ∑ x ∈ f i, d x ∧ ∑ x ∈ f i, d x ≤ hi) ∧
      ∀ i, i < j → f i ⊆ f (i+1) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, ?_, ?_⟩
      · intro i hi0
        have : i = 0 := by omega
        subst this
        simp [hlo, hhi]
      · intro i hi0; omega
    | succ j ih =>
      intro hj
      obtain ⟨f, hf, hmono⟩ := ih (by omega)
      obtain ⟨hAT, hAc, hA1, hA2⟩ := hf j le_rfl
      have hsd0 := Finset.sum_sdiff (f := d) hAT
      have hne : (T \ f j).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_eq_card hAT
        omega
      obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ x ∈ f j, d x := ⟨_, rfl⟩
      rw [← hS] at hA1 hA2 hsd0
      have hx : ∃ x, x ∈ T ∧ x ∉ f j ∧ lo < S + d x ∧ S + d x ≤ hi := by
        by_cases hS0 : S ≤ 0
        · by_contra hcon
          push_neg at hcon
          have : ∑ x ∈ T \ f j, d x < 0 := by
            apply Finset.sum_neg _ hne
            intro x hx
            rw [Finset.mem_sdiff] at hx
            by_contra hpos
            have h2 := hb x hx.1
            have h3 := hnz x hx.1
            have h4 : 0 < d x := by omega
            have h5 := hcon x hx.1 hx.2 (by linarith)
            linarith
          linarith
        · by_contra hcon
          push_neg at hcon
          have : 0 < ∑ x ∈ T \ f j, d x := by
            apply Finset.sum_pos _ hne
            intro x hx
            rw [Finset.mem_sdiff] at hx
            by_contra hpos
            have h2 := hb x hx.1
            have h3 := hnz x hx.1
            have h4 : d x < 0 := by omega
            have h5 := hcon x hx.1 hx.2 (by omega)
            linarith
          linarith
      obtain ⟨x, hxT, hxA, hx1, hx2⟩ := hx
      refine ⟨Function.update f (j+1) (insert x (f j)), ?_, ?_⟩
      · intro i hi1
        by_cases hij : i = j + 1
        · rw [hij, Function.update_self]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with h | h
            · rw [h]; exact hxT
            · exact hAT h
          · rw [Finset.card_insert_of_notMem hxA, hAc]
          · rw [Finset.sum_insert hxA, ← hS]; linarith
          · rw [Finset.sum_insert hxA, ← hS]; linarith
        · rw [Function.update_of_ne hij]
          exact hf i (by omega)
      · intro i hi1
        by_cases hij : i = j
        · rw [hij, Function.update_self, Function.update_of_ne (show j ≠ j + 1 by omega)]
          exact Finset.subset_insert _ _
        · rw [Function.update_of_ne (show i ≠ j + 1 by omega),
            Function.update_of_ne (show i + 1 ≠ j + 1 by omega)]
          exact hmono i (by omega)
  obtain ⟨f, hf, hmono⟩ := chain n (by omega)
  have hsub : ∀ a m, a + m ≤ n → f a ⊆ f (a + m) := by
    intro a m
    induction m with
    | zero => intro _; exact Finset.Subset.refl _
    | succ m ih =>
      intro h
      exact (ih (by omega)).trans (hmono (a + m) (by omega))
  have key : ∀ a b, a < b → b ≤ n → ∑ x ∈ f a, d x = ∑ x ∈ f b, d x →
      ∃ T' : Finset ℕ, T' ⊆ T ∧ 0 < T'.card ∧ T'.card ≤ n ∧ ∑ i ∈ T', d i = 0 := by
    intro a b hab hbn heq
    have hs : f a ⊆ f b := by
      have := hsub a (b - a) (by omega)
      rwa [Nat.add_sub_cancel' hab.le] at this
    have hc := Finset.card_sdiff_add_card_eq_card hs
    have hca := (hf a (by omega)).2.1
    have hcb := (hf b hbn).2.1
    have hsm := Finset.sum_sdiff (f := d) hs
    refine ⟨f b \ f a, ?_, ?_, ?_, ?_⟩
    · exact Finset.sdiff_subset.trans (hf b hbn).1
    · omega
    · omega
    · linarith
  have hmaps : ∀ i ∈ Finset.range (n+1), (∑ x ∈ f i, d x) ∈ Finset.Ioc lo hi := by
    intro i hi1
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ioc]
    exact (hf i (by omega)).2.2
  have hcardlt : (Finset.Ioc lo hi).card < (Finset.range (n+1)).card := by
    rw [Int.card_Ioc, Finset.card_range]
    omega
  obtain ⟨a, ha, b, hb', hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcardlt hmaps
  rw [Finset.mem_range] at ha hb'
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h (by omega) heq
  · exact key b a h (by omega) heq.symm

private theorem hpz_sorted_enum (n : ℕ) : ∀ (k : ℕ) (u : Fin (n+1) → ℕ), ∑ i, u i = k →
    ∃ α : ℕ → Fin (n+1), (∀ i j, i ≤ j → j < k → α i ≤ α j) ∧
      ∀ t, u t = ((Finset.range k).filter (fun j => α j = t)).card := by
  intro k
  induction k with
  | zero =>
    intro u hu
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i j _ hj; omega
    · intro t
      have := (Finset.sum_eq_zero_iff.mp hu) t (Finset.mem_univ t)
      simp [this]
  | succ k ih =>
    intro u hu
    have hex : ∃ p, u p ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have : ∑ i, u i = 0 := Finset.sum_eq_zero (fun i _ => hcon i)
      omega
    obtain ⟨p0, hp0⟩ := hex
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun q => u q ≠ 0)) id
      ⟨p0, by simp [hp0]⟩
    have hp' : u p ≠ 0 := (Finset.mem_filter.mp hp).2
    have hpm : ∀ q, u q ≠ 0 → q ≤ p := fun q hq => hpmax q (by simp [hq])
    obtain ⟨u', hu'⟩ : ∃ u' : Fin (n+1) → ℕ, ∀ t, u' t = if t = p then u p - 1 else u t :=
      ⟨_, fun _ => rfl⟩
    have hu't : ∀ t, u t = u' t + (if t = p then 1 else 0) := by
      intro t
      by_cases h : t = p
      · rw [hu' t, if_pos h, if_pos h, h]; omega
      · rw [hu' t, if_neg h, if_neg h]; omega
    have hsum' : ∑ i, u' i = k := by
      have : ∑ i, u i = ∑ i, u' i + 1 := by
        rw [Finset.sum_congr rfl (fun t _ => hu't t), Finset.sum_add_distrib]
        simp
      omega
    obtain ⟨α', hmono, hfib⟩ := ih u' hsum'
    have hle : ∀ i, i < k → α' i ≤ p := by
      intro i hi
      apply hpm
      have h1 := hfib (α' i)
      have h2 : 0 < ((Finset.range k).filter (fun j => α' j = α' i)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, rfl⟩⟩
      have h4 : u' (α' i) ≤ u (α' i) := by
        rw [hu't (α' i)]; exact Nat.le_add_right _ _
      omega
    refine ⟨fun j => if j < k then α' j else p, ?_, ?_⟩
    · intro i j hij hj
      by_cases hjk : j < k
      · have hik : i < k := by omega
        simp only [if_pos hjk, if_pos hik]
        exact hmono i j hij hjk
      · by_cases hik : i < k
        · simp only [if_neg hjk, if_pos hik]
          exact hle i hik
        · simp only [if_neg hjk, if_neg hik]
          exact le_rfl
    · intro t
      have hfc : (Finset.range k).filter (fun j => (if j < k then α' j else p) = t)
          = (Finset.range k).filter (fun j => α' j = t) := by
        apply Finset.filter_congr
        intro j hj
        rw [Finset.mem_range] at hj
        rw [if_pos hj]
      rw [Finset.range_add_one, Finset.filter_insert, hfc, hu't t, hfib t]
      simp only [lt_irrefl, if_false]
      by_cases h : p = t
      · rw [if_pos h, if_pos h.symm, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg h, if_neg (fun h' => h h'.symm), Nat.add_zero]

private theorem hpz_fiber_sums (n : ℕ) (α : ℕ → Fin (n+1)) (T : Finset ℕ) :
    (∑ t : Fin (n+1), (T.filter (fun j => α j = t)).card = T.card) ∧
    (∑ t : Fin (n+1), t.val * (T.filter (fun j => α j = t)).card = ∑ j ∈ T, (α j).val) := by
  constructor
  · exact (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (α x))).symm
  · rw [← Finset.sum_fiberwise T α (fun j => (α j).val)]
    apply Finset.sum_congr rfl
    intro t _
    have : ∑ j ∈ T.filter (fun j => α j = t), (α j).val
        = ∑ j ∈ T.filter (fun j => α j = t), t.val :=
      Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]

theorem Conjectures.Goldbach.Hpz83aTrade : (by
  classical
  exact
    ∀ (n : ℕ) (x y : Fin (n+1) → ℕ), x ≠ y →
      (∑ i, x i) = (∑ i, y i) → (∑ i : Fin (n+1), i.val * x i) = (∑ i : Fin (n+1), i.val * y i) →
      ∃ a b : Fin (n+1) → ℕ,
        (∀ i, a i ≤ x i - y i ∧ b i ≤ y i - x i) ∧
        0 < (∑ i, a i) ∧ (∑ i, a i) ≤ n ∧
        (∑ i, a i) = (∑ i, b i) ∧ (∑ i : Fin (n+1), i.val * a i) = (∑ i : Fin (n+1), i.val * b i)) := by
  intro n x y hxy hs hw
  have hpt : ∀ i, x i + (y i - x i) = y i + (x i - y i) := fun i => by omega
  have hS : ∑ i, (x i - y i) = ∑ i, (y i - x i) := by
    have : ∑ i, (x i + (y i - x i)) = ∑ i, (y i + (x i - y i)) :=
      Finset.sum_congr rfl (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    omega
  have hW : ∑ i : Fin (n+1), i.val * (x i - y i) = ∑ i : Fin (n+1), i.val * (y i - x i) := by
    have : ∑ i : Fin (n+1), (i.val * x i + i.val * (y i - x i))
        = ∑ i : Fin (n+1), (i.val * y i + i.val * (x i - y i)) :=
      Finset.sum_congr rfl (fun i _ => by rw [← Nat.mul_add, ← Nat.mul_add, hpt i])
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, ∑ i, (x i - y i) = k := ⟨_, rfl⟩
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    apply hxy
    funext i
    have h1 := (Finset.sum_eq_zero_iff.mp (hk.trans hk0')) i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff.mp (hS.symm.trans (hk.trans hk0'))) i (Finset.mem_univ i)
    omega
  by_cases hkn : k ≤ n
  · refine ⟨fun i => x i - y i, fun i => y i - x i, fun i => ⟨le_rfl, le_rfl⟩, ?_, ?_, hS, hW⟩
    · show 0 < ∑ i, (x i - y i)
      omega
    · show ∑ i, (x i - y i) ≤ n
      omega
  · obtain ⟨α, hαm, hαf⟩ := hpz_sorted_enum n k (fun i => x i - y i) hk
    obtain ⟨β, hβm, hβf⟩ := hpz_sorted_enum n k (fun i => y i - x i) (hS.symm.trans hk)
    have hαf' : ∀ t, x t - y t = ((Finset.range k).filter (fun j => α j = t)).card := hαf
    have hβf' : ∀ t, y t - x t = ((Finset.range k).filter (fun j => β j = t)).card := hβf
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ℤ, ∀ j, d j = ((α j).val : ℤ) - ((β j).val : ℤ) :=
      ⟨_, fun _ => rfl⟩
    have hnz : ∀ j ∈ Finset.range k, d j ≠ 0 := by
      intro j hj hd0
      rw [hd j] at hd0
      have hab : α j = β j := by
        apply Fin.ext
        omega
      have h1 : 0 < ((Finset.range k).filter (fun i => α i = α j)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      have h2 : 0 < ((Finset.range k).filter (fun i => β i = α j)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hab.symm⟩⟩
      have h3 := hαf' (α j)
      have h4 := hβf' (α j)
      omega
    have hch : ∀ i j, i < k → j < k → d i - d j ≤ n := by
      intro i j hi hj
      have b1 := (α i).isLt
      have b2 := (β i).isLt
      have b3 := (α j).isLt
      have b4 := (β j).isLt
      rw [hd i, hd j]
      rcases le_total i j with h | h
      · have h1 : (α i).val ≤ (α j).val := hαm i j h hj
        omega
      · have h1 : (β j).val ≤ (β i).val := hβm j i h hi
        omega
    have hdsum : ∀ T : Finset ℕ, (∑ j ∈ T, d j)
        = ((∑ j ∈ T, (α j).val : ℕ) : ℤ) - ((∑ j ∈ T, (β j).val : ℕ) : ℤ) := by
      intro T
      rw [Finset.sum_congr rfl (fun j _ => hd j), Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]
    have hsum0 : ∑ j ∈ Finset.range k, d j = 0 := by
      rw [hdsum, ← (hpz_fiber_sums n α _).2, ← (hpz_fiber_sums n β _).2]
      have e1 : ∑ t : Fin (n+1), t.val * ((Finset.range k).filter (fun j => α j = t)).card
          = ∑ t : Fin (n+1), t.val * (x t - y t) :=
        Finset.sum_congr rfl (fun t _ => by rw [hαf' t])
      have e2 : ∑ t : Fin (n+1), t.val * ((Finset.range k).filter (fun j => β j = t)).card
          = ∑ t : Fin (n+1), t.val * (y t - x t) :=
        Finset.sum_congr rfl (fun t _ => by rw [hβf' t])
      rw [e1, e2, hW]
      simp
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hkpos⟩
    obtain ⟨jmax, hjmax, hmax⟩ := Finset.exists_max_image (Finset.range k) d hne
    obtain ⟨jmin, hjmin, hmin⟩ := Finset.exists_min_image (Finset.range k) d hne
    have hlo : d jmin < 0 := by
      by_contra hcon
      have : 0 < ∑ j ∈ Finset.range k, d j := by
        apply Finset.sum_pos _ hne
        intro j hj
        have := hmin j hj
        have := hnz j hj
        omega
      omega
    have hhi : 0 ≤ d jmax := by
      by_contra hcon
      have : ∑ j ∈ Finset.range k, d j < 0 := by
        apply Finset.sum_neg _ hne
        intro j hj
        have := hmax j hj
        omega
      omega
    obtain ⟨T', hT', hc0, hcn, hz⟩ := hpz_zero_sum d (Finset.range k) (d jmin) (d jmax) n hlo hhi
      (hch jmax jmin (Finset.mem_range.mp hjmax) (Finset.mem_range.mp hjmin))
      (fun j hj => ⟨hmin j hj, hmax j hj⟩) hnz hsum0 (by rw [Finset.card_range]; omega)
    have hfa := hpz_fiber_sums n α T'
    have hfb := hpz_fiber_sums n β T'
    refine ⟨fun t => (T'.filter (fun j => α j = t)).card,
      fun t => (T'.filter (fun j => β j = t)).card, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      constructor
      · show (T'.filter (fun j => α j = t)).card ≤ x t - y t
        rw [hαf' t]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hT')
      · show (T'.filter (fun j => β j = t)).card ≤ y t - x t
        rw [hβf' t]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hT')
    · show 0 < ∑ t : Fin (n+1), (T'.filter (fun j => α j = t)).card
      rw [hfa.1]; exact hc0
    · show (∑ t : Fin (n+1), (T'.filter (fun j => α j = t)).card) ≤ n
      rw [hfa.1]; exact hcn
    · show (∑ t : Fin (n+1), (T'.filter (fun j => α j = t)).card)
        = ∑ t : Fin (n+1), (T'.filter (fun j => β j = t)).card
      rw [hfa.1, hfb.1]
    · show (∑ t : Fin (n+1), t.val * (T'.filter (fun j => α j = t)).card)
        = ∑ t : Fin (n+1), t.val * (T'.filter (fun j => β j = t)).card
      rw [hfa.2, hfb.2]
      have := hdsum T'
      rw [hz] at this
      omega
