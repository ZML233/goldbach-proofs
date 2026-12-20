import Mathlib

private lemma hpn18v_sq_eq_add_mul_pred (n : ℕ) : n ^ 2 = n + n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma hpn18v_offDiag_card_eq {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  have hdiag_sub : s.image (fun x => (x, x)) ⊆ s ×ˢ s := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hx, hx⟩
  have hdiag_card : (s.image (fun x => (x, x))).card = s.card :=
    Finset.card_image_of_injective s (fun _ _ h => (Prod.mk.inj h).1)
  have hoff : s.offDiag = (s ×ˢ s) \ s.image (fun x => (x, x)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_sdiff, Finset.mem_product,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro ⟨hx, hy, hne⟩
      exact ⟨⟨hx, hy⟩, fun ⟨a, _, ha1, ha2⟩ => hne (ha1.symm.trans ha2)⟩
    · intro ⟨⟨hx, hy⟩, hnot⟩
      exact ⟨hx, hy, fun heq => hnot ⟨x, hx, rfl, heq⟩⟩
  rw [hoff, Finset.card_sdiff, Finset.inter_eq_left.mpr hdiag_sub, Finset.card_product, hdiag_card]
  cases s.card with
  | zero => simp
  | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega

private lemma hpn18v_cs_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2) =
      2 * ((s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    have hpt : ∀ i ∈ s, (∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2) =
        (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
          ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i _
      have hsq : ∀ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hZ : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, ((f i : ℤ) ^ 2) := by linarith
  exact_mod_cast hZ

theorem Conjectures.Goldbach.Hpn18vVoteSpill : (by
  classical
  exact
    ∀ (S M : Finset ℕ) (c : ℕ → ℕ → ℕ), (∀ m ∈ M, 0 < m) →
    let b := fun (m r : ℕ) => (S.filter (fun x => x % m = r)).card

    ∀ (F : Finset ℕ) (d : ℕ), Disjoint S F →
    (∀ x ∈ S ∪ F, ∀ y ∈ S ∪ F, x ≠ y →
      (M.filter (fun m => x % m = y % m)).card ≤ d) →
    let H := ∑ x ∈ F, ((M.filter (fun m => 0 < c m (x % m))).card - d * S.card)
    let E := ∑ m ∈ M, ∑ r ∈ Finset.range m, (c m r - b m r)
    H ^ 2 ≤ E * (H + d * F.card * (F.card - 1))) := by
  classical
  dsimp only
  intro S M c hM F d hdisj hd
  set b := fun (m r : ℕ) => (S.filter (fun x => x % m = r)).card
  set H := ∑ x ∈ F, ((M.filter (fun m => 0 < c m (x % m))).card - d * S.card)
  set E := ∑ m ∈ M, ∑ r ∈ Finset.range m, (c m r - b m r)
  set G := fun x : ℕ => M.filter (fun m => 0 < c m (x % m) ∧ b m (x % m) = 0)
  set t := fun x : ℕ => (M.filter (fun m => 0 < c m (x % m))).card - d * S.card
  have ht_le : ∀ x ∈ F, t x ≤ (G x).card := by
    intro x hx
    set Ax := M.filter (fun m => 0 < c m (x % m))
    set Sh := M.filter (fun m => 0 < b m (x % m))
    have hsub1 : Ax ⊆ G x ∪ Sh := by
      intro m hm
      have hmM : m ∈ M := (Finset.mem_filter.mp hm).1
      have hcpos : 0 < c m (x % m) := (Finset.mem_filter.mp hm).2
      by_cases hb0 : b m (x % m) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmM, hcpos, hb0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmM, Nat.pos_of_ne_zero hb0⟩)
    have hsub2 : Sh ⊆ S.biUnion (fun y => M.filter (fun m => x % m = y % m)) := by
      intro m hm
      have hmM : m ∈ M := (Finset.mem_filter.mp hm).1
      have hbpos : 0 < b m (x % m) := (Finset.mem_filter.mp hm).2
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hbpos
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hymod : y % m = x % m := (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hmM, hymod.symm⟩⟩
    have hSh_le : Sh.card ≤ d * S.card := by
      calc Sh.card
        _ ≤ (S.biUnion (fun y => M.filter (fun m => x % m = y % m))).card :=
            Finset.card_le_card hsub2
        _ ≤ ∑ y ∈ S, (M.filter (fun m => x % m = y % m)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ S, d := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hne : x ≠ y := by
              intro heq
              subst heq
              exact Finset.disjoint_left.mp hdisj hy hx
            exact hd x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy) hne
        _ = d * S.card := by simp [mul_comm]
    have hAx_le : Ax.card ≤ (G x).card + Sh.card :=
      (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
    change Ax.card - d * S.card ≤ (G x).card
    omega
  let G' : ℕ → Finset ℕ := fun x =>
    if hx : x ∈ F then (Finset.exists_subset_card_eq (ht_le x hx)).choose else ∅
  have hG'_sub : ∀ x ∈ F, G' x ⊆ G x := by
    intro x hx
    simp only [G', hx, dite_true]
    exact (Finset.exists_subset_card_eq (ht_le x hx)).choose_spec.1
  have hG'_card : ∀ x ∈ F, (G' x).card = t x := by
    intro x hx
    simp only [G', hx, dite_true]
    exact (Finset.exists_subset_card_eq (ht_le x hx)).choose_spec.2
  set Bext : Finset (Σ _ : ℕ, ℕ) :=
    M.sigma (fun m => (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r))
  have hBext_le_E : Bext.card ≤ E := by
    rw [Finset.card_sigma]
    refine Finset.sum_le_sum fun m _ => ?_
    calc ((Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r)).card
      _ = ∑ _r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r), 1 := by simp
      _ ≤ ∑ r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r), (c m r - b m r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hcond := (Finset.mem_filter.mp hr).2
          omega
      _ ≤ ∑ r ∈ Finset.range m, (c m r - b m r) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  set k : (Σ _ : ℕ, ℕ) → ℕ :=
    fun p => (F.filter (fun x => p.1 ∈ G' x ∧ x % p.1 = p.2)).card
  have hsum_k : (∑ p ∈ Bext, k p) = H := by
    have h1 : (∑ p ∈ Bext, k p) =
        ∑ x ∈ F, ∑ p ∈ Bext, (if p.1 ∈ G' x ∧ x % p.1 = p.2 then 1 else 0) := by
      simp only [k, Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_sigma]
    have hinner : ∀ m ∈ M,
        (∑ r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r),
          if m ∈ G' x ∧ x % m = r then 1 else 0) =
        if m ∈ G' x then 1 else 0 := by
      intro m hm
      by_cases hmG' : m ∈ G' x
      · have hmG : m ∈ G x := hG'_sub x hx hmG'
        have hcond : 0 < c m (x % m) ∧ b m (x % m) = 0 := (Finset.mem_filter.mp hmG).2
        have hmem : x % m ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt x (hM m hm)), hcond.2, hcond.1⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hmG')]
        have hcongr : ∀ r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r),
            (if m ∈ G' x ∧ x % m = r then (1 : ℕ) else 0) = if x % m = r then 1 else 0 := by
          intro r _
          simp [hmG']
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq,
          ite_eq_left_of_eq_true _ _ (eq_true hmem)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hmG')]
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [hmG']
    rw [Finset.sum_congr rfl hinner, ← Finset.card_filter]
    have hsubM : G' x ⊆ M := (hG'_sub x hx).trans (Finset.filter_subset _ _)
    have hfeq : M.filter (fun m => m ∈ G' x) = G' x := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubM]
    rw [hfeq, hG'_card x hx]
  have hsum_pairs : (∑ p ∈ Bext, k p * (k p - 1)) ≤ d * F.card * (F.card - 1) := by
    have hstep : ∀ p ∈ Bext, k p * (k p - 1) =
        ∑ q ∈ F.offDiag,
          if p.1 ∈ G' q.1 ∧ q.1 % p.1 = p.2 ∧ p.1 ∈ G' q.2 ∧ q.2 % p.1 = p.2 then 1 else 0 := by
      intro p _
      set Up := F.filter (fun x => p.1 ∈ G' x ∧ x % p.1 = p.2)
      change Up.card * (Up.card - 1) = _
      rw [← hpn18v_offDiag_card_eq Up, ← Finset.card_filter]
      congr 1
      ext ⟨x, y⟩
      simp only [Up, Finset.mem_offDiag, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    calc (∑ q ∈ F.offDiag, ∑ p ∈ Bext,
            if p.1 ∈ G' q.1 ∧ q.1 % p.1 = p.2 ∧ p.1 ∈ G' q.2 ∧ q.2 % p.1 = p.2 then 1 else 0)
      _ ≤ ∑ _q ∈ F.offDiag, d := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : q.1 ∈ F := (Finset.mem_offDiag.mp hq).1
          have hq2 : q.2 ∈ F := (Finset.mem_offDiag.mp hq).2.1
          have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
          rw [Finset.sum_sigma]
          have hm_le : ∀ m ∈ M,
              (∑ r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r),
                if m ∈ G' q.1 ∧ q.1 % m = r ∧ m ∈ G' q.2 ∧ q.2 % m = r then 1 else 0) ≤
              if q.1 % m = q.2 % m then 1 else 0 := by
            intro m _
            by_cases hmod : q.1 % m = q.2 % m
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hmod)]
              calc (∑ r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r),
                      if m ∈ G' q.1 ∧ q.1 % m = r ∧ m ∈ G' q.2 ∧ q.2 % m = r then 1 else 0)
                _ ≤ ∑ r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r),
                      if q.1 % m = r then 1 else 0 := by
                    refine Finset.sum_le_sum fun r _ => ?_
                    by_cases hr : q.1 % m = r
                    · simp only [hr, ite_true]
                      split_ifs <;> omega
                    · simp [hr]
                _ ≤ 1 := by
                    rw [Finset.sum_ite_eq]
                    split_ifs <;> omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hmod)]
              have hz : (∑ r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r),
                  if m ∈ G' q.1 ∧ q.1 % m = r ∧ m ∈ G' q.2 ∧ q.2 % m = r then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun r _ => ?_
                have hfalse : ¬ (m ∈ G' q.1 ∧ q.1 % m = r ∧ m ∈ G' q.2 ∧ q.2 % m = r) := by
                  intro h
                  exact hmod (h.2.1.trans h.2.2.2.symm)
                simp [hfalse]
              omega
          calc (∑ m ∈ M, ∑ r ∈ (Finset.range m).filter (fun r => b m r = 0 ∧ 0 < c m r),
                  if m ∈ G' q.1 ∧ q.1 % m = r ∧ m ∈ G' q.2 ∧ q.2 % m = r then 1 else 0)
            _ ≤ ∑ m ∈ M, if q.1 % m = q.2 % m then 1 else 0 := Finset.sum_le_sum hm_le
            _ = (M.filter (fun m => q.1 % m = q.2 % m)).card := (Finset.card_filter _ _).symm
            _ ≤ d := hd q.1 (Finset.mem_union_right _ hq1) q.2 (Finset.mem_union_right _ hq2) hne
      _ = d * F.card * (F.card - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hpn18v_offDiag_card_eq]
          ring
  have hsum_sq : (∑ p ∈ Bext, (k p) ^ 2) ≤ H + d * F.card * (F.card - 1) := by
    have hsplit : (∑ p ∈ Bext, (k p) ^ 2) =
        (∑ p ∈ Bext, k p) + ∑ p ∈ Bext, k p * (k p - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => hpn18v_sq_eq_add_mul_pred (k p)
    rw [hsplit, hsum_k]
    exact Nat.add_le_add_left hsum_pairs H
  calc H ^ 2
    _ = (∑ p ∈ Bext, k p) ^ 2 := by rw [hsum_k]
    _ ≤ Bext.card * ∑ p ∈ Bext, (k p) ^ 2 := hpn18v_cs_nat Bext k
    _ ≤ E * (H + d * F.card * (F.card - 1)) := Nat.mul_le_mul hBext_le_E hsum_sq
