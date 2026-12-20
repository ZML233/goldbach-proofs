import Mathlib

private def bmean (n : ℕ) (h : (Fin n → Bool) → ℚ) : ℚ :=
  (∑ w : Fin n → Bool, h w) / (2 : ℚ) ^ n

private def snocB {n : ℕ} (w' : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc w' b

private def dropLast {n : ℕ} (S : Finset (Fin (n + 1) × Bool)) : Finset (Fin n × Bool) :=
  Finset.univ.filter (fun p : Fin n × Bool => (Fin.castSucc p.1, p.2) ∈ S)

private def liftSet {n : ℕ} (S : Finset (Fin n × Bool)) : Finset (Fin (n + 1) × Bool) :=
  S.image (fun p : Fin n × Bool => (Fin.castSucc p.1, p.2))

private lemma mem_dropLast {n : ℕ} {S : Finset (Fin (n + 1) × Bool)} {p : Fin n × Bool} :
    p ∈ dropLast S ↔ (Fin.castSucc p.1, p.2) ∈ S := by
  simp [dropLast]

private lemma mem_liftSet {n : ℕ} {S : Finset (Fin n × Bool)} {q : Fin (n + 1) × Bool} :
    q ∈ liftSet S ↔ ∃ p ∈ S, (Fin.castSucc p.1, p.2) = q := by
  simp [liftSet]

private lemma survive_snoc {n : ℕ} (B : Finset (Fin (n + 1) × Bool))
    (w' : Fin n → Bool) (b : Bool) :
    B.filter (fun p => (snocB w' b) p.1 = p.2)
      = liftSet ((dropLast B).filter (fun p : Fin n × Bool => w' p.1 = p.2)) ∪
        (if (Fin.last n, b) ∈ B then {(Fin.last n, b)} else ∅) := by
  classical
  ext q
  constructor
  · intro hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqB, hqeq⟩ := hq
    rw [Finset.mem_union]
    rcases Fin.eq_castSucc_or_eq_last q.1 with ⟨j, hj⟩ | hj
    · left
      rw [mem_liftSet]
      refine ⟨(j, q.2), ?_, ?_⟩
      · rw [Finset.mem_filter, mem_dropLast]
        constructor
        · have hqB' : (q.1, q.2) ∈ B := by simpa using hqB
          rw [hj] at hqB'
          exact hqB'
        · simpa [snocB, hj] using hqeq
      · apply Prod.ext
        · exact hj.symm
        · rfl
    · right
      have hb : q.2 = b := by
        have h := hqeq
        rw [hj] at h
        simp [snocB] at h
        exact h.symm
      by_cases hmem : (Fin.last n, b) ∈ B
      · rw [if_pos hmem, Finset.mem_singleton]
        apply Prod.ext
        · exact hj
        · exact hb
      · exfalso
        apply hmem
        have hq' : q = (Fin.last n, b) := by
          apply Prod.ext
          · exact hj
          · exact hb
        rwa [hq'] at hqB
  · intro hq
    rw [Finset.mem_union] at hq
    rw [Finset.mem_filter]
    rcases hq with hq | hq
    · rw [mem_liftSet] at hq
      obtain ⟨p, hp, hpq⟩ := hq
      rw [Finset.mem_filter, mem_dropLast] at hp
      obtain ⟨hpB, hpw⟩ := hp
      constructor
      · rw [← hpq]
        exact hpB
      · rw [← hpq]
        simpa [snocB] using hpw
    · by_cases hmem : (Fin.last n, b) ∈ B
      · rw [if_pos hmem, Finset.mem_singleton] at hq
        constructor
        · rw [hq]
          exact hmem
        · rw [hq]
          simp [snocB]
      · rw [if_neg hmem] at hq
        exact absurd hq (Finset.notMem_empty _)

private lemma bmean_congr {n : ℕ} {h k : (Fin n → Bool) → ℚ}
    (heq : ∀ w, h w = k w) : bmean n h = bmean n k := by
  simp only [bmean]
  rw [Finset.sum_congr rfl (fun w _ => heq w)]

private lemma bmean_le_bmean {n : ℕ} {h k : (Fin n → Bool) → ℚ}
    (hle : ∀ w, h w ≤ k w) : bmean n h ≤ bmean n k := by
  simp only [bmean]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun w _ => hle w)

private lemma bmean_add_div2 (n : ℕ) (h k : (Fin n → Bool) → ℚ) :
    bmean n (fun w => (h w + k w) / 2) = (bmean n h + bmean n k) / 2 := by
  simp only [bmean]
  field_simp
  rw [Finset.mul_sum]
  have hterm : ∀ x : Fin n → Bool, 2 * ((h x + k x) / 2) = h x + k x := by
    intro x
    ring
  simp only [hterm]
  rw [Finset.sum_add_distrib]

private lemma bmean_succ (n : ℕ) (H : (Fin (n + 1) → Bool) → ℚ) :
    bmean (n + 1) H
      = (bmean n (fun w' => H (Fin.snoc w' false)) + bmean n (fun w' => H (Fin.snoc w' true))) / 2 := by
  have hsum : (∑ w : Fin (n + 1) → Bool, H w)
      = ∑ b : Bool, ∑ w' : Fin n → Bool, H (Fin.snoc w' b) := by
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.2 p.1
        invFun := fun w => (w (Fin.last n), fun i => w (Fin.castSucc i))
        left_inv := by
          intro p
          obtain ⟨b, w'⟩ := p
          apply Prod.ext
          · simp
          · funext i; simp
        right_inv := by
          intro w
          change Fin.snoc (Fin.init w) (w (Fin.last n)) = w
          exact Fin.snoc_init_self w }
    calc (∑ w : Fin (n + 1) → Bool, H w)
        = ∑ p : Bool × (Fin n → Bool), H (e p) := (Equiv.sum_comp e H).symm
      _ = ∑ b : Bool, ∑ w' : Fin n → Bool, H (e (b, w')) := by rw [Fintype.sum_prod_type]
      _ = ∑ b : Bool, ∑ w' : Fin n → Bool, H (Fin.snoc w' b) := rfl
  simp only [bmean]
  rw [hsum, Fintype.sum_bool, pow_succ]
  have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma prod_avg_ineq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℚ) (i : ι) (h : ∀ k, k ≠ i → a k = b k) :
    ((∏ k, a k) + (∏ k, b k)) / 2 = ∏ k, (a k + b k) / 2 := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => (a k + b k) / 2) (Finset.mem_univ i)]
  have hprod : (∏ k ∈ Finset.univ.erase i, a k) = ∏ k ∈ Finset.univ.erase i, (a k + b k) / 2 := by
    apply Finset.prod_congr rfl
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [h k hki]
    ring
  have hprod2 : (∏ k ∈ Finset.univ.erase i, b k) = ∏ k ∈ Finset.univ.erase i, (a k + b k) / 2 := by
    apply Finset.prod_congr rfl
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [← h k hki]
    ring
  rw [hprod, hprod2]
  ring

private lemma prod_avg_ineq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℚ) (i j : ι) (hij : i ≠ j)
    (hagree : ∀ k, k ≠ i → k ≠ j → a k = b k)
    (hnn : ∀ k, 0 ≤ a k ∧ 0 ≤ b k)
    (hsign : 0 ≤ (b i - a i) * (a j - b j)) :
    ((∏ k, a k) + (∏ k, b k)) / 2 ≤ ∏ k, (a k + b k) / 2 := by
  let D : Finset ι := (Finset.univ.erase i).erase j
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hproda : (∏ k, a k) = a i * (a j * ∏ k ∈ D, a k) := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) a hjmem]
  have hprodb : (∏ k, b k) = b i * (b j * ∏ k ∈ D, b k) := by
    rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) b hjmem]
  have hprodc : (∏ k, (a k + b k) / 2)
      = ((a i + b i) / 2) * (((a j + b j) / 2) * ∏ k ∈ D, (a k + b k) / 2) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (a k + b k) / 2) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => (a k + b k) / 2) hjmem]
  let C : ℚ := ∏ k ∈ D, (a k + b k) / 2
  have hDa : (∏ k ∈ D, a k) = C := by
    apply Finset.prod_congr rfl
    intro k hk
    have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [hagree k hk2 hk1]
    ring
  have hDb : (∏ k ∈ D, b k) = C := by
    apply Finset.prod_congr rfl
    intro k hk
    have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [← hagree k hk2 hk1]
    ring
  have hCnn : 0 ≤ C := by
    apply Finset.prod_nonneg
    intro k hk
    have hk' := hnn k
    exact div_nonneg (add_nonneg hk'.1 hk'.2) (by norm_num)
  rw [hproda, hprodb, hprodc, hDa, hDb]
  have hkey : ((a i + b i) / 2) * (((a j + b j) / 2) * C) - ((a i * (a j * C)) + (b i * (b j * C))) / 2
      = C * ((b i - a i) * (a j - b j)) / 4 := by ring
  have hnonneg : 0 ≤ C * ((b i - a i) * (a j - b j)) / 4 := div_nonneg (mul_nonneg hCnn hsign) (by norm_num)
  linarith

private theorem blocks_mean_le :
    ∀ (n : ℕ) (m : ℕ) (B : Fin m → Finset (Fin n × Bool))
      (f : Fin m → Finset (Fin n × Bool) → ℚ),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i A, 0 ≤ f i A) → (∀ i A D, A ⊆ D → f i D ≤ f i A) →
      (∑ w : Fin n → Bool, ∏ i, f i ((B i).filter fun p => w p.1 = p.2)) / (2:ℚ)^n ≤
        ∏ i, (∑ w : Fin n → Bool, f i ((B i).filter fun p => w p.1 = p.2)) / (2:ℚ)^n := by
  intro n
  induction n with
  | zero =>
      intro m B f hdisj hnn hanti
      have hzero : ∀ h : (Fin 0 → Bool) → ℚ,
          (∑ w : Fin 0 → Bool, h w) = h (fun i => i.elim0) := by
        intro h
        apply Finset.sum_eq_single (fun i : Fin 0 => i.elim0)
        · intro b _ hb
          exact absurd (funext (fun i => i.elim0)) hb
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simp only [bmean, pow_zero, div_one]
      rw [hzero (fun w => ∏ i, f i ((B i).filter fun p => w p.1 = p.2))]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro i _
      exact (hzero (fun w => f i ((B i).filter fun p => w p.1 = p.2))).symm
  | succ n ih =>
      intro m B f hdisj hnn hanti
      change bmean (n + 1) (fun w : Fin (n + 1) → Bool => ∏ i, f i ((B i).filter fun p => w p.1 = p.2))
        ≤ ∏ i, bmean (n + 1) (fun w : Fin (n + 1) → Bool => f i ((B i).filter fun p => w p.1 = p.2))
      by_cases hm0 : m = 0
      · subst m
        have hcard : (Fintype.card (Fin (n + 1) → Bool) : ℚ) = (2 : ℚ) ^ (n + 1) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast
          rfl
        simp only [bmean, Fin.prod_univ_zero]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        have hpos : (0 : ℚ) < 2 ^ (n + 1) := by positivity
        field_simp
        norm_num
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        set B' : Fin m → Finset (Fin n × Bool) := fun i => dropLast (B i) with hB'def
        set f' : Fin m → Finset (Fin n × Bool) → ℚ := fun i S =>
          (f i (liftSet S ∪ (if (Fin.last n, false) ∈ B i then {(Fin.last n, false)} else ∅)) +
           f i (liftSet S ∪ (if (Fin.last n, true) ∈ B i then {(Fin.last n, true)} else ∅))) / 2 with hf'def
        have hB'disj : ∀ i j, i ≠ j → Disjoint (B' i) (B' j) := by
          intro i j hij
          rw [Finset.disjoint_left]
          intro p hp hp'
          have h1 : (Fin.castSucc p.1, p.2) ∈ B i := by
            have h := hp
            simp only [hB'def] at h
            exact mem_dropLast.mp h
          have h2 : (Fin.castSucc p.1, p.2) ∈ B j := by
            have h := hp'
            simp only [hB'def] at h
            exact mem_dropLast.mp h
          exact (Finset.disjoint_left.mp (hdisj i j hij) h1) h2
        have hf'nn : ∀ i A, 0 ≤ f' i A := by
          intro i A
          have h1 := hnn i (liftSet A ∪ (if (Fin.last n, false) ∈ B i then {(Fin.last n, false)} else ∅))
          have h2 := hnn i (liftSet A ∪ (if (Fin.last n, true) ∈ B i then {(Fin.last n, true)} else ∅))
          simp only [hf'def]
          exact div_nonneg (add_nonneg h1 h2) (by norm_num)
        have hf'anti : ∀ i A D, A ⊆ D → f' i D ≤ f' i A := by
          intro i A D hAD
          have hsub0 : liftSet A ∪ (if (Fin.last n, false) ∈ B i then {(Fin.last n, false)} else ∅)
              ⊆ liftSet D ∪ (if (Fin.last n, false) ∈ B i then {(Fin.last n, false)} else ∅) := by
            intro x hx
            rw [Finset.mem_union] at hx ⊢
            rcases hx with hx | hx
            · left
              exact Finset.image_subset_image hAD hx
            · right
              exact hx
          have hsub1 : liftSet A ∪ (if (Fin.last n, true) ∈ B i then {(Fin.last n, true)} else ∅)
              ⊆ liftSet D ∪ (if (Fin.last n, true) ∈ B i then {(Fin.last n, true)} else ∅) := by
            intro x hx
            rw [Finset.mem_union] at hx ⊢
            rcases hx with hx | hx
            · left
              exact Finset.image_subset_image hAD hx
            · right
              exact hx
          have h1 := hanti i _ _ hsub0
          have h2 := hanti i _ _ hsub1
          simp only [hf'def]
          linarith
        have huniq0 : ∀ i j : Fin m, (Fin.last n, false) ∈ B i → (Fin.last n, false) ∈ B j → i = j := by
          intro i j hi hj
          by_contra hij
          exact (Finset.disjoint_left.mp (hdisj i j hij) hi) hj
        have huniq1 : ∀ i j : Fin m, (Fin.last n, true) ∈ B i → (Fin.last n, true) ∈ B j → i = j := by
          intro i j hi hj
          by_contra hij
          exact (Finset.disjoint_left.mp (hdisj i j hij) hi) hj
        have hsurv : ∀ (i : Fin m) (w' : Fin n → Bool) (b : Bool),
            f i ((B i).filter (fun p => (snocB w' b) p.1 = p.2))
              = f i (liftSet (((B' i).filter (fun p => w' p.1 = p.2))) ∪
                (if (Fin.last n, b) ∈ B i then {(Fin.last n, b)} else ∅)) := by
          intro i w' b
          rw [survive_snoc (B i) w' b]
        set G0 : (Fin n → Bool) → ℚ := fun w' => ∏ i, f i ((B i).filter (fun p => (snocB w' false) p.1 = p.2)) with hG0def
        set G1 : (Fin n → Bool) → ℚ := fun w' => ∏ i, f i ((B i).filter (fun p => (snocB w' true) p.1 = p.2)) with hG1def
        set H : (Fin n → Bool) → ℚ := fun w' => ∏ i, f' i ((B' i).filter (fun p => w' p.1 = p.2)) with hHdef
        have hpoint : ∀ w' : Fin n → Bool, (G0 w' + G1 w') / 2 ≤ H w' := by
          intro w'
          set S : Fin m → Finset (Fin n × Bool) := fun i => (B' i).filter (fun p => w' p.1 = p.2) with hSdef
          set a : Fin m → ℚ := fun i => f i (liftSet (S i) ∪ (if (Fin.last n, false) ∈ B i then {(Fin.last n, false)} else ∅)) with hadef
          set b : Fin m → ℚ := fun i => f i (liftSet (S i) ∪ (if (Fin.last n, true) ∈ B i then {(Fin.last n, true)} else ∅)) with hbdef
          have hG0eq : G0 w' = ∏ i, a i := by
            simp only [hG0def]
            apply Finset.prod_congr rfl
            intro i _
            simp only [hadef, hSdef]
            exact hsurv i w' false
          have hG1eq : G1 w' = ∏ i, b i := by
            simp only [hG1def]
            apply Finset.prod_congr rfl
            intro i _
            simp only [hbdef, hSdef]
            exact hsurv i w' true
          have hHeq : H w' = ∏ i, (a i + b i) / 2 := by
            simp only [hHdef]
            apply Finset.prod_congr rfl
            intro i _
            simp only [hf'def, hadef, hbdef, hSdef]
          have hab_nn : ∀ i, 0 ≤ a i ∧ 0 ≤ b i := by
            intro i
            constructor
            · simp only [hadef]; exact hnn i _
            · simp only [hbdef]; exact hnn i _
          have hab_eq : ∀ i, ¬ (Fin.last n, false) ∈ B i → ¬ (Fin.last n, true) ∈ B i → a i = b i := by
            intro i h0 h1
            simp only [hadef, hbdef, if_neg h0, if_neg h1, Finset.union_empty]
          have ha_le_ba : ∀ i, (Fin.last n, false) ∈ B i → ¬ (Fin.last n, true) ∈ B i → a i ≤ b i := by
            intro i hi0 hi1
            have hsub : liftSet (S i) ⊆ liftSet (S i) ∪ (if (Fin.last n, false) ∈ B i then {(Fin.last n, false)} else ∅) := Finset.subset_union_left
            have hh := hanti i (liftSet (S i)) (liftSet (S i) ∪ (if (Fin.last n, false) ∈ B i then {(Fin.last n, false)} else ∅)) hsub
            simp only [hadef, hbdef]
            rw [if_pos hi0, if_neg hi1, Finset.union_empty]
            simpa [if_pos hi0] using hh
          have hb_le_ab : ∀ i, (Fin.last n, true) ∈ B i → ¬ (Fin.last n, false) ∈ B i → b i ≤ a i := by
            intro i hi1 hi0
            have hsub : liftSet (S i) ⊆ liftSet (S i) ∪ (if (Fin.last n, true) ∈ B i then {(Fin.last n, true)} else ∅) := Finset.subset_union_left
            have hh := hanti i (liftSet (S i)) (liftSet (S i) ∪ (if (Fin.last n, true) ∈ B i then {(Fin.last n, true)} else ∅)) hsub
            simp only [hadef, hbdef]
            rw [if_pos hi1, if_neg hi0, Finset.union_empty]
            simpa [if_pos hi1] using hh
          have hineq : (∏ i, a i + ∏ i, b i) / 2 ≤ ∏ i, (a i + b i) / 2 := by
            by_cases hboth : ∃ i : Fin m, (Fin.last n, false) ∈ B i ∧ (Fin.last n, true) ∈ B i
            · obtain ⟨i, hi0, hi1⟩ := hboth
              have hother : ∀ k, k ≠ i → a k = b k := by
                intro k hk
                exact hab_eq k (fun h => hk (huniq0 k i h hi0)) (fun h => hk (huniq1 k i h hi1))
              exact le_of_eq (prod_avg_ineq_one a b i hother)
            · by_cases h0ex : ∃ i : Fin m, (Fin.last n, false) ∈ B i
              · obtain ⟨i0, hi0⟩ := h0ex
                have hnot1 : ¬ (Fin.last n, true) ∈ B i0 := fun h1 => hboth ⟨i0, hi0, h1⟩
                by_cases h1ex : ∃ j : Fin m, (Fin.last n, true) ∈ B j
                · obtain ⟨j1, hj1⟩ := h1ex
                  have hij : i0 ≠ j1 := by
                    intro heq
                    subst heq
                    exact hboth ⟨i0, hi0, hj1⟩
                  have hnot0j : ¬ (Fin.last n, false) ∈ B j1 := fun h0 => hij (huniq0 i0 j1 hi0 h0)
                  refine prod_avg_ineq_two a b i0 j1 hij ?_ hab_nn ?_
                  · intro k hk0 hk1
                    exact hab_eq k (fun h => hk0 (huniq0 k i0 h hi0)) (fun h => hk1 (huniq1 k j1 h hj1))
                  · exact mul_nonneg (sub_nonneg.mpr (ha_le_ba i0 hi0 hnot1)) (sub_nonneg.mpr (hb_le_ab j1 hj1 hnot0j))
                · push_neg at h1ex
                  have hother : ∀ k, k ≠ i0 → a k = b k := by
                    intro k hk
                    exact hab_eq k (fun h => hk (huniq0 k i0 h hi0)) (fun h => h1ex k h)
                  exact le_of_eq (prod_avg_ineq_one a b i0 hother)
              · push_neg at h0ex
                by_cases h1ex : ∃ j : Fin m, (Fin.last n, true) ∈ B j
                · obtain ⟨j1, hj1⟩ := h1ex
                  have hother : ∀ k, k ≠ j1 → a k = b k := by
                    intro k hk
                    exact hab_eq k (fun h => h0ex k h) (fun h => hk (huniq1 k j1 h hj1))
                  exact le_of_eq (prod_avg_ineq_one a b j1 hother)
                · push_neg at h1ex
                  have hall : ∀ k, a k = b k := fun k => hab_eq k (h0ex k) (h1ex k)
                  exact le_of_eq (prod_avg_ineq_one a b ⟨0, hmpos⟩ (fun k _ => hall k))
          rw [hG0eq, hG1eq, hHeq]
          exact hineq
        have hmean_i : ∀ i : Fin m,
            bmean n (fun w' : Fin n → Bool => f' i ((B' i).filter fun p => w' p.1 = p.2))
              = bmean (n + 1) (fun w : Fin (n + 1) → Bool => f i ((B i).filter fun p => w p.1 = p.2)) := by
          intro i
          set g : (Fin (n + 1) → Bool) → ℚ := fun w => f i ((B i).filter fun p => w p.1 = p.2) with hgdef
          have hpt : ∀ w' : Fin n → Bool,
              f' i ((B' i).filter fun p => w' p.1 = p.2)
                = (g (snocB w' false) + g (snocB w' true)) / 2 := by
            intro w'
            simp only [hf'def, hgdef]
            rw [← hsurv i w' false, ← hsurv i w' true]
          calc bmean n (fun w' : Fin n → Bool => f' i ((B' i).filter fun p => w' p.1 = p.2))
              = bmean n (fun w' => (g (snocB w' false) + g (snocB w' true)) / 2) := bmean_congr hpt
            _ = (bmean n (fun w' => g (snocB w' false)) + bmean n (fun w' => g (snocB w' true))) / 2 := bmean_add_div2 n _ _
            _ = bmean (n + 1) g := by
                  rw [bmean_succ]
                  simp only [snocB]

        have hstep1 : bmean (n + 1) (fun w : Fin (n + 1) → Bool => ∏ i, f i ((B i).filter fun p => w p.1 = p.2))
            ≤ bmean n H := by
          rw [bmean_succ]
          change (bmean n G0 + bmean n G1) / 2 ≤ bmean n H
          rw [← bmean_add_div2 n G0 G1]
          exact bmean_le_bmean hpoint
        calc bmean (n + 1) (fun w : Fin (n + 1) → Bool => ∏ i, f i ((B i).filter fun p => w p.1 = p.2))
            ≤ bmean n H := hstep1
          _ ≤ ∏ i, bmean n (fun w' : Fin n → Bool => f' i ((B' i).filter fun p => w' p.1 = p.2)) :=
              ih m B' f' hB'disj hf'nn hf'anti
          _ = ∏ i, bmean (n + 1) (fun w : Fin (n + 1) → Bool => f i ((B i).filter fun p => w p.1 = p.2)) := by
              apply Finset.prod_congr rfl
              intro i _
              exact hmean_i i

theorem Conjectures.Goldbach.Hpz71mBlocks : (by
  classical
  exact
    ∀ (n m : ℕ) (B : Fin m → Finset (Fin n × Bool))
      (f : Fin m → Finset (Fin n × Bool) → ℚ),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i A, 0 ≤ f i A) → (∀ i A D, A ⊆ D → f i D ≤ f i A) →
      let g := fun (i : Fin m) (w : Fin n → Bool) => f i ((B i).filter fun p => w p.1 = p.2)
      (∑ w : Fin n → Bool, ∏ i, g i w) / (2:ℚ)^n ≤
        ∏ i, (∑ w : Fin n → Bool, g i w) / (2:ℚ)^n) := by
  classical
  intro n m B f hdisj hnn hanti
  dsimp only
  exact blocks_mean_le n m B f hdisj hnn hanti
