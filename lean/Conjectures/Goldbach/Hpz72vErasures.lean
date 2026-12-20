import Mathlib

private lemma coprime_zero_of_all_zero {q r : ℕ} (hq : 0 < q) (hqr : q < r)
    (hcop : Nat.Coprime q r) (f : ℕ → ℤ)
    (hQ : ∀ i < q, (∑ x ∈ (Finset.range (q + r - 1)).filter (fun x => HMod.hMod x q = i), f x) = 0)
    (hR : ∀ j < r, (∑ x ∈ (Finset.range (q + r - 1)).filter (fun x => HMod.hMod x r = j), f x) = 0) :
    ∀ x < q + r - 1, f x = 0 := by
  have hmid : ∀ x, q - 1 ≤ x → x < r → f x = 0 := by
    intro x hlo hhi
    have hfib : (Finset.range (q + r - 1)).filter (fun y => HMod.hMod y r = x) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hmod⟩
        have hdiv : y / r < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hdm : r * (y / r) + HMod.hMod y r = y := Nat.div_add_mod y r
        by_cases h0 : y / r = 0
        · rw [h0, mul_zero, zero_add] at hdm; omega
        · have h1 : y / r = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hdiv) (Nat.pos_of_ne_zero h0)
          rw [h1, mul_one] at hdm; omega
      · rintro rfl; exact ⟨by omega, Nat.mod_eq_of_lt hhi⟩
    have := hR x hhi
    rw [hfib, Finset.sum_singleton] at this
    exact this
  have hpairR : ∀ j < q - 1, f j + f (j + r) = 0 := by
    intro j hj
    have hfib : (Finset.range (q + r - 1)).filter (fun y => HMod.hMod y r = j) = {j, j + r} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hmod⟩
        have hdiv : y / r < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hdm : r * (y / r) + HMod.hMod y r = y := Nat.div_add_mod y r
        by_cases h0 : y / r = 0
        · left; rw [h0, mul_zero, zero_add] at hdm; omega
        · right; have h1 : y / r = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hdiv) (Nat.pos_of_ne_zero h0)
          rw [h1, mul_one] at hdm; omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
        · exact ⟨by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩
    have := hR j (by omega)
    rw [hfib, Finset.sum_pair (by omega)] at this
    exact this
  have hQ_sub : ∀ i < q,
      (∑ x ∈ (Finset.range (q - 1)).filter (fun x => x = i), f x) +
      (∑ j ∈ (Finset.range (q - 1)).filter (fun j => HMod.hMod (j + r) q = i), f (j + r)) = 0 := by
    intro i hi
    have hsplit : Finset.range (q + r - 1) =
        Finset.range (q - 1) ∪ (Finset.Ico (q - 1) r ∪ Finset.Ico r (q + r - 1)) := by
      ext y
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.range (q - 1)) (Finset.Ico (q - 1) r ∪ Finset.Ico r (q + r - 1)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hy1 hy2
      omega
    have hdisj2 : Disjoint (Finset.Ico (q - 1) r) (Finset.Ico r (q + r - 1)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_Ico] at hy1 hy2
      omega
    have h := hQ i hi
    rw [hsplit, Finset.filter_union, Finset.filter_union,
      Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.union_subset (Finset.filter_subset _ _ |>.trans Finset.subset_union_left) (Finset.filter_subset _ _ |>.trans Finset.subset_union_right)) hdisj1),
      Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj2)] at h
    have hmid_sum : ∑ x ∈ (Finset.Ico (q - 1) r).filter (fun x => HMod.hMod x q = i), f x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
      exact hmid x this.1 this.2
    have hfirst : (Finset.range (q - 1)).filter (fun x => HMod.hMod x q = i) =
        (Finset.range (q - 1)).filter (fun x => x = i) := by
      refine Finset.filter_congr fun x hx => ?_
      have := Finset.mem_range.mp hx
      rw [Nat.mod_eq_of_lt (by omega)]
    have hthird : ∑ x ∈ (Finset.Ico r (q + r - 1)).filter (fun x => HMod.hMod x q = i), f x =
        ∑ j ∈ (Finset.range (q - 1)).filter (fun j => HMod.hMod (j + r) q = i), f (j + r) := by
      refine Finset.sum_bij (fun x _ => x - r) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
        have h2 := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rwa [show x - r + r = x by omega]
      · intro x1 hx1 x2 hx2 heq
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
        omega
      · intro j hj
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have h2 := (Finset.mem_filter.mp hj).2
        exact ⟨j + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩, by omega⟩
      · intro x hx
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
        congr 1; omega
    rw [hmid_sum, zero_add, hfirst, hthird] at h
    exact h
  have hf_ext_zero : ∀ k : ℕ, f (if k < q - 1 then k else q - 1) = 0 := by
    haveI : NeZero q := ⟨by omega⟩
    let g : ZMod q → ℤ := fun z => if z.val < q - 1 then f z.val else 0
    have hstep : ∀ z : ZMod q, g (z + (r : ZMod q)) = g z := by
      intro z
      let i := (z + (r : ZMod q)).val
      have hi : i < q := ZMod.val_lt _
      have hsub := hQ_sub i hi
      have hterm1 : ∑ x ∈ (Finset.range (q - 1)).filter (fun x => x = i), f x = g (z + (r : ZMod q)) := by
        dsimp only [g]
        by_cases hlt : i < q - 1
        · have hsing : (Finset.range (q - 1)).filter (fun x => x = i) = {i} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hlt, h⟩⟩
          rw [hsing, Finset.sum_singleton, if_pos hlt]
        · have hemp : (Finset.range (q - 1)).filter (fun x => x = i) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            rintro ⟨hx, rfl⟩; exact hlt hx
          rw [hemp, Finset.sum_empty, if_neg hlt]
      have hterm2 : ∑ j ∈ (Finset.range (q - 1)).filter (fun j => HMod.hMod (j + r) q = i), f (j + r) = -g z := by
        dsimp only [g]
        have huniq : ∀ j < q, HMod.hMod (j + r) q = i ↔ j = z.val := by
          intro j hj
          constructor
          · intro hmod
            have hz : ((j : ZMod q) + (r : ZMod q)) = z + (r : ZMod q) := by
              apply ZMod.val_injective
              rw [show (j : ZMod q) + (r : ZMod q) = ((j + r : ℕ) : ZMod q) by push_cast; rfl, ZMod.val_natCast]
              exact hmod
            have hjz : (j : ZMod q) = z := add_right_cancel hz
            have := congr_arg ZMod.val hjz
            rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hj] at this
          · rintro rfl
            have hz : ((z.val : ZMod q) + (r : ZMod q)) = z + (r : ZMod q) := by simp
            have := congr_arg ZMod.val hz
            rwa [show (z.val : ZMod q) + (r : ZMod q) = ((z.val + r : ℕ) : ZMod q) by push_cast; rfl,
              ZMod.val_natCast] at this
        by_cases hlt : z.val < q - 1
        · have hsing : (Finset.range (q - 1)).filter (fun j => HMod.hMod (j + r) q = i) = {z.val} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hj, hmod⟩; exact (huniq j (by omega)).mp hmod
            · rintro rfl; exact ⟨hlt, (huniq z.val (ZMod.val_lt z)).mpr rfl⟩
          rw [hsing, Finset.sum_singleton, if_pos hlt]
          linarith [hpairR z.val hlt]
        · have hemp : (Finset.range (q - 1)).filter (fun j => HMod.hMod (j + r) q = i) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            rintro ⟨hj, hmod⟩; have := (huniq j (by omega)).mp hmod; omega
          rw [hemp, Finset.sum_empty, if_neg hlt, neg_zero]
      rw [hterm1, hterm2] at hsub
      linarith
    have hg_zero : ∀ z : ZMod q, g z = 0 := by
      have h0 : g ((q - 1 : ℕ) : ZMod q) = 0 := by
        dsimp only [g]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        simp
      have hiter : ∀ m : ℕ, g (((q - 1 : ℕ) : ZMod q) + (m : ZMod q) * (r : ZMod q)) = 0 := by
        intro m
        induction m with
        | zero => simpa using h0
        | succ m ihm =>
          have : ((q - 1 : ℕ) : ZMod q) + ((m + 1 : ℕ) : ZMod q) * (r : ZMod q) =
              (((q - 1 : ℕ) : ZMod q) + (m : ZMod q) * (r : ZMod q)) + (r : ZMod q) := by
            push_cast; ring
          rw [this, hstep, ihm]
      intro z
      have hunit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop.symm
      obtain ⟨u, hu⟩ := hunit
      let w : ZMod q := (z - ((q - 1 : ℕ) : ZMod q)) * (↑u⁻¹ : ZMod q)
      have hw := hiter w.val
      have heq : ((q - 1 : ℕ) : ZMod q) + (w.val : ZMod q) * (r : ZMod q) = z := by
        rw [ZMod.natCast_zmod_val, ← hu]
        simp [w, mul_assoc]
      rwa [heq] at hw
    intro k
    by_cases hk : k < q - 1
    · simp only [hk, ↓reduceIte]
      have := hg_zero (k : ZMod q)
      dsimp only [g] at this
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), if_pos hk] at this
    · simp only [hk, ↓reduceIte]
      exact hmid (q - 1) le_rfl (by omega)
  intro x hx
  by_cases h1 : x < q - 1
  · have := hf_ext_zero x; simpa [h1] using this
  · by_cases h2 : x < r
    · exact hmid x (by omega) h2
    · have hj : x - r < q - 1 := by omega
      have hp := hpairR (x - r) hj
      have hfz : f (x - r) = 0 := by have := hf_ext_zero (x - r); simpa [hj] using this
      rw [show x - r + r = x by omega] at hp
      linarith

private lemma coprime_witness_two {q r : ℕ} (hq : 0 < q) (hqr : q < r)
    (hcop : Nat.Coprime q r) (E F : Finset ℕ)
    (hE : E ⊆ Finset.range q) (hF : F ⊆ Finset.range r)
    (h2 : 2 ≤ E.card + F.card) :
    ∃ A ⊆ Finset.range (q + r - 1), ∃ B ⊆ Finset.range (q + r - 1), A ≠ B ∧
      (∀ i ∈ Finset.range q \ E,
        (A.filter fun x => HMod.hMod x q = i).card = (B.filter fun x => HMod.hMod x q = i).card) ∧
      (∀ j ∈ Finset.range r \ F,
        (A.filter fun x => HMod.hMod x r = j).card = (B.filter fun x => HMod.hMod x r = j).card) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  have hunit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop.symm
  obtain ⟨ur, hur⟩ := hunit
  -- Map i < q to its step index m in {0, ..., q-1} where i ≡ (q-1) + m*r (mod q).
  let idxOf : ℕ → ℕ := fun i => (((i : ZMod q) - ((q - 1 : ℕ) : ZMod q)) * (↑ur⁻¹ : ZMod q)).val
  have hidx_lt : ∀ i, idxOf i < q := fun i => ZMod.val_lt _
  have hidx_eq : ∀ i < q, ((q - 1 : ℕ) : ZMod q) + (idxOf i : ZMod q) * (r : ZMod q) = (i : ZMod q) := by
    intro i _
    dsimp only [idxOf]
    rw [ZMod.natCast_zmod_val, ← hur]
    simp [mul_assoc]
  have hidx_inj : ∀ i1 < q, ∀ i2 < q, idxOf i1 = idxOf i2 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    have : (i1 : ZMod q) = (i2 : ZMod q) := by rw [← hidx_eq i1 h1, ← hidx_eq i2 h2, heq]
    have := congr_arg ZMod.val this
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  have hidx_zero_iff : ∀ i < q, idxOf i = 0 ↔ i = q - 1 := by
    intro i hi
    constructor
    · intro h0
      have h := hidx_eq i hi
      rw [h0] at h
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      have := congr_arg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi] at this
      exact this.symm
    · rintro rfl; dsimp only [idxOf]; simp
  have hidx_succ : ∀ j < q - 1, idxOf (HMod.hMod (j + r) q) = HMod.hMod (idxOf j + 1) q := by
    intro j hj
    have hj_pos : 0 < idxOf j := by
      have : idxOf j ≠ 0 := fun h => by have := (hidx_zero_iff j (by omega)).mp h; omega
      omega
    have hval : ((HMod.hMod (j + r) q : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) + ((idxOf j + 1 : ℕ) : ZMod q) * (r : ZMod q) := by
      rw [show ((HMod.hMod (j + r) q : ℕ) : ZMod q) = ((j + r : ℕ) : ZMod q) by rw [ZMod.natCast_mod]]
      push_cast
      rw [← hidx_eq j (by omega)]
      ring
    dsimp only [idxOf]
    rw [hval]
    have hsimp : (((q - 1 : ℕ) : ZMod q) + ((idxOf j + 1 : ℕ) : ZMod q) * (r : ZMod q) - ((q - 1 : ℕ) : ZMod q)) * (↑ur⁻¹ : ZMod q) =
        ((idxOf j + 1 : ℕ) : ZMod q) := by
      rw [← hur]; simp [mul_assoc]
    rw [hsimp, ZMod.val_natCast]
  -- Core vertex positions in {0, ..., 2q-2}:
  let posL : ℕ → ℕ := fun i => if idxOf i = 0 then 0 else 2 * (q - idxOf i)
  let posR : ℕ → ℕ := fun j => 2 * (q - idxOf j) - 1
  -- Core anchor of any vertex in L ⊔ R:
  let V := (E.image Sum.inl) ∪ (F.image Sum.inr)
  have hVcard : 2 ≤ V.card := by
    have hdisj : Disjoint (E.image (Sum.inl (β := ℕ))) (F.image (Sum.inr (α := ℕ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
    exact h2
  obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
  let anchor : ℕ ⊕ ℕ → ℕ := fun u =>
    match u with
    | Sum.inl i => posL i
    | Sum.inr j => if j < q - 1 then posR j else posL (HMod.hMod j q)
  -- Order u, v so anchor u ≤ anchor v:
  obtain ⟨u, v, huV, hvV, huv, hap⟩ :
      ∃ u v : ℕ ⊕ ℕ, u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ anchor u ≤ anchor v := by
    rcases le_total (anchor u0) (anchor v0) with h | h
    · exact ⟨u0, v0, hu0, hv0, huv0, h⟩
    · exact ⟨v0, u0, hv0, hu0, huv0.symm, h⟩
  let pu := anchor u
  let pv := anchor v
  let sgn : ℕ → ℤ := fun s => if pu ≤ s ∧ s < pv then (if Even (s - pu) then 1 else -1) else 0
  let sgnEnd : ℤ := if Even (pv - 1 - pu) then 1 else -1
  let isLeaf : ℕ ⊕ ℕ → Bool := fun w =>
    match w with
    | Sum.inl _ => false
    | Sum.inr j => decide (q - 1 ≤ j)
  -- Define signed indicator f : ℕ → ℤ on Finset.range (q + r - 1):
  let f : ℕ → ℤ := fun x =>
    if x < q - 1 then
      -- core edge between posR x = 2(q - idxOf x) - 1 and posL x = 2(q - idxOf x)
      sgn (2 * (q - idxOf x) - 1)
    else if x < r then
      -- leaf edge connecting L(x % q) and R(x)
      if pu = pv then
        if u = Sum.inr x then 1 else if v = Sum.inr x then -1 else 0
      else
        if u = Sum.inr x then -1 else if v = Sum.inr x then -sgnEnd else 0
    else
      -- core edge x = j + r (j < q - 1) connecting R(j) and L((j + r) % q)
      sgn (2 * (q - idxOf (x - r)) - 2)
  have hf_vals : ∀ x, f x = -1 ∨ f x = 0 ∨ f x = 1 := by
    intro x; dsimp only [f, sgn, sgnEnd]
    split_ifs <;> simp
  let A := (Finset.range (q + r - 1)).filter (fun x => f x = 1)
  let B := (Finset.range (q + r - 1)).filter (fun x => f x = -1)
  have hsum_f : ∀ (P : ℕ → Prop) [DecidablePred P],
      ((A.filter P).card : ℤ) - ((B.filter P).card : ℤ) =
      ∑ x ∈ (Finset.range (q + r - 1)).filter P, f x := by
    intro P _
    have h1 : ((A.filter P).card : ℤ) = ∑ x ∈ (Finset.range (q + r - 1)).filter P, (if f x = 1 then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      have : ((Finset.range (q + r - 1)).filter P).filter (fun x => f x = 1) = A.filter P := by
        ext x; simp only [Finset.mem_filter, A]; tauto
      rw [this]; simp
    have h2 : ((B.filter P).card : ℤ) = ∑ x ∈ (Finset.range (q + r - 1)).filter P, (if f x = -1 then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      have : ((Finset.range (q + r - 1)).filter P).filter (fun x => f x = -1) = B.filter P := by
        ext x; simp only [Finset.mem_filter, B]; tauto
      rw [this]; simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases hf_vals x with h | h | h <;> simp [h]
  -- Helper: alternating sum of two consecutive core edges cancels in the interior.
  have hsgn_cancel : ∀ k : ℕ, 0 < k →
      (if k < 2 * q - 2 then sgn k else 0) + sgn (k - 1) =
      (if k = pu ∧ pu < pv then 1 else 0) + (if k = pv ∧ pu < pv then sgnEnd else 0) := by
    intro k hk
    by_cases hlt : pu < pv
    · have hpv_lt : pv ≤ 2 * q - 2 := by
        have hpos_le : ∀ w ∈ V, anchor w ≤ 2 * q - 2 := by
          intro w hw
          rcases Finset.mem_union.mp hw with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            dsimp only [anchor, posL]; split_ifs with h0
            · omega
            · have := hidx_lt i; omega
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
            dsimp only [anchor]; split_ifs with hltj
            · have hj_ne : idxOf j ≠ 0 := fun h0 => by
                have := (hidx_zero_iff j (by omega)).mp h0; omega
              dsimp only [posR]
              have := hidx_lt j; omega
            · dsimp only [posL]; split_ifs with h0
              · omega
              · have := hidx_lt (HMod.hMod j q); omega
        exact hpos_le v hvV
      by_cases h1 : k = pu
      · subst h1
        have hlt_b : pu < 2 * q - 2 := by omega
        rw [ite_eq_left hlt_b]
        have h1s : sgn (pu - 1) = 0 := by simp [sgn]; omega
        have h0s : sgn pu = 1 := by simp [sgn, hlt]
        rw [h1s, h0s, add_zero, ite_eq_left ⟨rfl, hlt⟩,
          ite_eq_right (by omega : ¬ (pu = pv ∧ pu < pv)), add_zero]
      · by_cases h2 : k = pv
        · subst h2
          have h1s : (if pv < 2 * q - 2 then sgn pv else 0) = 0 := by
            split_ifs <;> simp [sgn]
          rw [h1s, zero_add]
          simp [sgn, sgnEnd, h1, hlt, show pu ≤ pv - 1 by omega, show pv - 1 < pv by omega]
        · have hnot : ¬ (k = pu ∧ pu < pv) := fun h => h1 h.1
          have hnot2 : ¬ (k = pv ∧ pu < pv) := fun h => h2 h.1
          rw [if_neg hnot, if_neg hnot2, add_zero]
          by_cases hin : pu < k ∧ k < pv
          · have hk_lt : k < 2 * q - 2 := by omega
            rw [if_pos hk_lt]
            dsimp only [sgn]
            have hcond1 : pu ≤ k ∧ k < pv := ⟨by omega, hin.2⟩
            have hcond2 : pu ≤ k - 1 ∧ k - 1 < pv := ⟨by omega, by omega⟩
            rw [ite_eq_left hcond1, ite_eq_left hcond2]
            have hpar : Even (k - pu) ↔ ¬ Even (k - 1 - pu) := by
              rw [show k - pu = (k - 1 - pu) + 1 by omega, Nat.even_add_one]
            by_cases he : Even (k - 1 - pu)
            · have hno : ¬ Even (k - pu) := fun h => hpar.mp h he
              rw [ite_eq_right hno, ite_eq_left he]; ring
            · have hyes : Even (k - pu) := hpar.mpr he
              rw [ite_eq_left hyes, ite_eq_right he]; ring
          · have ha : (if k < 2 * q - 2 then sgn k else 0) = 0 := by
              split_ifs <;> simp [sgn] <;> omega
            have hb : sgn (k - 1) = 0 := by simp [sgn]; omega
            rw [ha, hb, add_zero]
    · have heq : pu = pv := by omega
      have ha : sgn k = 0 := by simp [sgn]; omega
      have hb : sgn (k - 1) = 0 := by simp [sgn]; omega
      simp [ha, hb, hlt]
  -- Extract vertex validity:
  have hv_mem : ∀ w ∈ V, match w with | Sum.inl i => i < q | Sum.inr j => j < r := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h; exact Finset.mem_range.mp (hE hi)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h; exact Finset.mem_range.mp (hF hj)
  have hu_lt := hv_mem u huV
  have hv_lt := hv_mem v hvV
  have hpos_le_all : ∀ w ∈ V, anchor w ≤ 2 * q - 2 := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      dsimp only [anchor, posL]; by_cases h0 : idxOf i = 0
      · rw [ite_eq_left h0]; omega
      · rw [ite_eq_right h0]; have := hidx_lt i; omega
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      dsimp only [anchor]; by_cases hltj : j < q - 1
      · rw [ite_eq_left hltj]; dsimp only [posR]
        have hj_ne : idxOf j ≠ 0 := fun h0 => by have := (hidx_zero_iff j (by omega)).mp h0; omega
        have := hidx_lt j; omega
      · rw [ite_eq_right hltj]; dsimp only [posL]; by_cases h0 : idxOf (HMod.hMod j q) = 0
        · rw [ite_eq_left h0]; omega
        · rw [ite_eq_right h0]; have := hidx_lt (HMod.hMod j q); omega
  have hpu_le : pu ≤ 2 * q - 2 := hpos_le_all u huV
  have hpv_le : pv ≤ 2 * q - 2 := hpos_le_all v hvV
  let rval : ℕ ⊕ ℕ → ℕ := fun w => match w with | Sum.inl _ => 0 | Sum.inr j => j
  -- Helper for leaf contribution at L(i):
  have hleaf_L : ∀ i < q,
      ∑ x ∈ (Finset.Ico (q - 1) r).filter (fun x => HMod.hMod x q = i), f x =
      (if u = Sum.inr (rval u) ∧ (q - 1 ≤ rval u ∧ rval u < r ∧ HMod.hMod (rval u) q = i)
        then (if pu = pv then 1 else -1) else 0) +
      (if v = Sum.inr (rval v) ∧ (q - 1 ≤ rval v ∧ rval v < r ∧ HMod.hMod (rval v) q = i)
        then (if pu = pv then -1 else -sgnEnd) else 0) := by
    intro i _
    have hsplit_uv : ∀ x ∈ (Finset.Ico (q - 1) r).filter (fun x => HMod.hMod x q = i),
        f x = (if u = Sum.inr x then (if pu = pv then 1 else -1) else 0) +
              (if v = Sum.inr x then (if pu = pv then -1 else -sgnEnd) else 0) := by
      intro x hx
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
      dsimp only [f]
      rw [ite_eq_right (by omega : ¬ x < q - 1), ite_eq_left h1.2]
      by_cases hp : pu = pv
      · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp]
        by_cases hux : u = Sum.inr x
        · have hvx : v ≠ Sum.inr x := fun h => huv (hux.trans h.symm)
          rw [ite_eq_left hux, ite_eq_left hux, ite_eq_right hvx, add_zero]
        · by_cases hvx : v = Sum.inr x
          · simp only [hux, hvx, ite_true, ite_false, zero_add]
          · simp only [hux, hvx, ite_false, add_zero]
      · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]
        by_cases hux : u = Sum.inr x
        · have hvx : v ≠ Sum.inr x := fun h => huv (hux.trans h.symm)
          simp only [hux, hvx, ite_true, ite_false, add_zero]
        · by_cases hvx : v = Sum.inr x
          · simp only [hux, hvx, ite_true, ite_false, zero_add]
          · simp only [hux, hvx, ite_false, add_zero]
    rw [Finset.sum_congr rfl hsplit_uv, Finset.sum_add_distrib]
    congr 1
    · cases u with
      | inl _ => simp
      | inr ju =>
        simp only [rval, Sum.inr.injEq, true_and]
        by_cases hc : q - 1 ≤ ju ∧ ju < r ∧ HMod.hMod ju q = i
        · rw [ite_eq_left hc]
          have hmem : ju ∈ (Finset.Ico (q - 1) r).filter (fun x => HMod.hMod x q = i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩, hc.2.2⟩
          rw [Finset.sum_eq_single ju (fun x _ hne => by simp [Ne.symm hne]) (fun h => absurd hmem h)]
          simp
        · rw [ite_eq_right hc]
          refine Finset.sum_eq_zero fun x hx => ?_
          have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
          have h2 := (Finset.mem_filter.mp hx).2
          have hne : ju ≠ x := by rintro rfl; exact hc ⟨h1.1, h1.2, h2⟩
          simp [hne]
    · cases v with
      | inl _ => simp
      | inr jv =>
        simp only [rval, Sum.inr.injEq, true_and]
        by_cases hc : q - 1 ≤ jv ∧ jv < r ∧ HMod.hMod jv q = i
        · rw [ite_eq_left hc]
          have hmem : jv ∈ (Finset.Ico (q - 1) r).filter (fun x => HMod.hMod x q = i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩, hc.2.2⟩
          rw [Finset.sum_eq_single jv (fun x _ hne => by simp [Ne.symm hne]) (fun h => absurd hmem h)]
          simp
        · rw [ite_eq_right hc]
          refine Finset.sum_eq_zero fun x hx => ?_
          have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
          have h2 := (Finset.mem_filter.mp hx).2
          have hne : jv ≠ x := by rintro rfl; exact hc ⟨h1.1, h1.2, h2⟩
          simp [hne]
  -- Non-emptiness of symmetric difference (A ≠ B):
  have hAB_ne : A ≠ B := by
    intro hAB
    by_cases hp : pu = pv
    · -- At least one of u, v must be a leaf since anchor is injective on core vertices.
      have hex_leaf : ∃ j, q - 1 ≤ j ∧ j < r ∧ (u = Sum.inr j ∨ v = Sum.inr j) := by
        by_contra hnone; push Not at hnone
        have hpos_inj : ∀ w1 w2, anchor w1 = anchor w2 →
            (∀ j, q - 1 ≤ j → j < r → w1 ≠ Sum.inr j) →
            (∀ j, q - 1 ≤ j → j < r → w2 ≠ Sum.inr j) →
            (match w1 with | Sum.inl i => i < q | Sum.inr j => j < r) →
            (match w2 with | Sum.inl i => i < q | Sum.inr j => j < r) → w1 = w2 := by
          intro w1 w2 heq hn1 hn2 hl1 hl2
          cases w1 with
          | inl i1 =>
            cases w2 with
            | inl i2 =>
              congr 1; dsimp only [anchor, posL] at heq
              by_cases h1 : idxOf i1 = 0 <;> by_cases h2 : idxOf i2 = 0
              · exact hidx_inj i1 hl1 i2 hl2 (by omega)
              · simp [h1, h2] at heq; have := hidx_lt i2; omega
              · simp [h1, h2] at heq; have := hidx_lt i1; omega
              · simp [h1, h2] at heq; have := hidx_lt i1; have := hidx_lt i2
                exact hidx_inj i1 hl1 i2 hl2 (by omega)
            | inr j2 =>
              have hlt2 : j2 < q - 1 := by
                by_contra h; exact hn2 j2 (by omega) hl2 rfl
              dsimp only [anchor, posL, posR] at heq
              rw [if_pos hlt2] at heq
              have := hidx_lt j2
              split_ifs at heq <;> omega
          | inr j1 =>
            have hlt1 : j1 < q - 1 := by
              by_contra h; exact hn1 j1 (by omega) hl1 rfl
            cases w2 with
            | inl i2 =>
              dsimp only [anchor, posL, posR] at heq
              rw [if_pos hlt1] at heq
              have := hidx_lt j1
              split_ifs at heq <;> omega
            | inr j2 =>
              have hlt2 : j2 < q - 1 := by
                by_contra h; exact hn2 j2 (by omega) hl2 rfl
              dsimp only [anchor, posR] at heq
              rw [if_pos hlt1, if_pos hlt2] at heq
              have hj1 := hidx_lt j1; have hj2 := hidx_lt j2
              congr 1; exact hidx_inj j1 (by omega) j2 (by omega) (by omega)
        exact huv (hpos_inj u v hp (fun j h1 h2 h => (hnone j h1 h2).1 h)
          (fun j h1 h2 h => (hnone j h1 h2).2 h) hu_lt hv_lt)
      obtain ⟨j, hj1, hj2, huj | hvj⟩ := hex_leaf
      · have hf1 : f j = 1 := by
          dsimp only [f]; rw [ite_eq_right (by omega : ¬ j < q - 1), ite_eq_left hj2,
            ite_eq_left hp, ite_eq_left huj]
        have hmemA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf1⟩
        rw [hAB] at hmemA
        have := (Finset.mem_filter.mp hmemA).2; linarith
      · have hne_uj : u ≠ Sum.inr j := fun h => huv (h.trans hvj.symm)
        have hf1 : f j = -1 := by
          dsimp only [f]; rw [ite_eq_right (by omega : ¬ j < q - 1), ite_eq_left hj2,
            ite_eq_left hp, ite_eq_right hne_uj, ite_eq_left hvj]
        have hmemB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf1⟩
        rw [← hAB] at hmemB
        have := (Finset.mem_filter.mp hmemB).2; linarith
    · -- pu < pv, so s = pu has |sgn pu| = 1.
      have hlt : pu < pv := lt_of_le_of_ne hap hp
      have hpu_bound : pu < 2 * q - 2 := by omega
      by_cases hodd : Odd pu
      · obtain ⟨t, ht⟩ := hodd
        have hm_pos : 0 < q - 1 - t := by omega
        have hm_lt : q - 1 - t < q := by omega
        let j := HMod.hMod (q - 1 + (q - 1 - t) * r) q
        have hj_lt : j < q := Nat.mod_lt _ hq
        have hj_idx : idxOf j = q - 1 - t := by
          dsimp only [idxOf, j]
          rw [ZMod.natCast_mod]
          push_cast
          have hsimp : (((q - 1 : ℕ) : ZMod q) + ((q - 1 - t : ℕ) : ZMod q) * (r : ZMod q) - ((q - 1 : ℕ) : ZMod q)) * (↑ur⁻¹ : ZMod q) =
              ((q - 1 - t : ℕ) : ZMod q) := by
            rw [← hur]; simp [mul_assoc]
          rw [hsimp, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
        have hj_lt_q1 : j < q - 1 := by
          have : j ≠ q - 1 := fun h => by
            have := (hidx_zero_iff j hj_lt).mpr h; omega
          omega
        have hf1 : f j = 1 := by
          dsimp only [f]
          rw [ite_eq_left hj_lt_q1]
          have : 2 * (q - idxOf j) - 1 = pu := by omega
          rw [this]; simp [sgn, hlt]
        have hmemA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf1⟩
        rw [hAB] at hmemA
        have := (Finset.mem_filter.mp hmemA).2; linarith
      · have hev : Even pu := Nat.not_odd_iff_even.mp hodd
        obtain ⟨t, ht⟩ := hev
        have hm_pos : 0 < q - 1 - t := by omega
        have hm_lt : q - 1 - t < q := by omega
        let j := HMod.hMod (q - 1 + (q - 1 - t) * r) q
        have hj_lt : j < q := Nat.mod_lt _ hq
        have hj_idx : idxOf j = q - 1 - t := by
          dsimp only [idxOf, j]
          rw [ZMod.natCast_mod]
          push_cast
          have hsimp : (((q - 1 : ℕ) : ZMod q) + ((q - 1 - t : ℕ) : ZMod q) * (r : ZMod q) - ((q - 1 : ℕ) : ZMod q)) * (↑ur⁻¹ : ZMod q) =
              ((q - 1 - t : ℕ) : ZMod q) := by
            rw [← hur]; simp [mul_assoc]
          rw [hsimp, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
        have hj_lt_q1 : j < q - 1 := by
          have : j ≠ q - 1 := fun h => by
            have := (hidx_zero_iff j hj_lt).mpr h; omega
          omega
        have hf1 : f (j + r) = 1 := by
          dsimp only [f]
          rw [ite_eq_right (by omega : ¬ j + r < q - 1), ite_eq_right (by omega : ¬ j + r < r)]
          rw [show j + r - r = j by omega]
          have : 2 * (q - idxOf j) - 2 = pu := by omega
          rw [this]; simp [sgn, hlt]
        have hmemA : j + r ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf1⟩
        rw [hAB] at hmemA
        have := (Finset.mem_filter.mp hmemA).2; linarith
  refine ⟨A, Finset.filter_subset _ _, B, Finset.filter_subset _ _, hAB_ne, ?_, ?_⟩
  · -- Mod q bins outside E:
    intro i hi
    have hilt : i < q := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
    have hiE : i ∉ E := (Finset.mem_sdiff.mp hi).2
    have hiu : u ≠ Sum.inl i := fun h => hiE (by
      rw [h] at huV
      rcases Finset.mem_union.mp huV with h1 | h2
      · obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp h1; cases heq; exact hi'
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; cases heq)
    have hiv : v ≠ Sum.inl i := fun h => hiE (by
      rw [h] at hvV
      rcases Finset.mem_union.mp hvV with h1 | h2
      · obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp h1; cases heq; exact hi'
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; cases heq)
    suffices h0 : ((A.filter fun x => HMod.hMod x q = i).card : ℤ) -
        ((B.filter fun x => HMod.hMod x q = i).card : ℤ) = 0 by omega
    rw [hsum_f]
    have hsplit : Finset.range (q + r - 1) =
        Finset.range (q - 1) ∪ (Finset.Ico (q - 1) r ∪ Finset.Ico r (q + r - 1)) := by
      ext y; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range (q - 1)) (Finset.Ico (q - 1) r ∪ Finset.Ico r (q + r - 1)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico (q - 1) r) (Finset.Ico r (q + r - 1)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.filter_union, Finset.filter_union,
      Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.union_subset (Finset.filter_subset _ _ |>.trans Finset.subset_union_left) (Finset.filter_subset _ _ |>.trans Finset.subset_union_right)) hd1),
      Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd2)]
    -- First sum: x ∈ range (q-1) with x = i
    have hS1 : ∑ x ∈ (Finset.range (q - 1)).filter (fun x => HMod.hMod x q = i), f x =
        if 0 < posL i then sgn (posL i - 1) else 0 := by
      by_cases hilt1 : i < q - 1
      · have hsing : (Finset.range (q - 1)).filter (fun x => HMod.hMod x q = i) = {i} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hmod⟩; rwa [Nat.mod_eq_of_lt (by omega)] at hmod
          · rintro rfl; exact ⟨hilt1, Nat.mod_eq_of_lt hilt⟩
        rw [hsing, Finset.sum_singleton]
        dsimp only [f]; rw [ite_eq_left hilt1]
        have hi0 : idxOf i ≠ 0 := fun h => by have := (hidx_zero_iff i hilt).mp h; omega
        have := hidx_lt i
        have hposLi : posL i = 2 * (q - idxOf i) := by dsimp only [posL]; exact ite_eq_right hi0
        rw [hposLi, ite_eq_left (by omega : 0 < 2 * (q - idxOf i))]
      · have hemp : (Finset.range (q - 1)).filter (fun x => HMod.hMod x q = i) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro ⟨hx, hmod⟩; rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
        rw [hemp, Finset.sum_empty]
        have hi_eq : i = q - 1 := by omega
        subst hi_eq
        have h0 : idxOf (q - 1) = 0 := (hidx_zero_iff (q - 1) (by omega)).mpr rfl
        have hposLi : posL (q - 1) = 0 := by dsimp only [posL]; exact ite_eq_left h0
        simp [hposLi]
    -- Second sum: leaf edges hitting L(i)
    have hS2 := hleaf_L i hilt
    -- Third sum: x = j + r with (j + r) % q = i
    have hS3 : ∑ x ∈ (Finset.Ico r (q + r - 1)).filter (fun x => HMod.hMod x q = i), f x =
        if posL i < 2 * q - 2 then sgn (posL i) else 0 := by
      let jp := HMod.hMod (i + (q - HMod.hMod r q)) q
      have hjp_lt : jp < q := Nat.mod_lt _ hq
      have hjp_mod : HMod.hMod (jp + r) q = i := by
        have hz : ((jp + r : ℕ) : ZMod q) = (i : ZMod q) := by
          dsimp only [jp]
          rw [Nat.cast_add, ZMod.natCast_mod]
          have hrmod : ((q - HMod.hMod r q : ℕ) : ZMod q) = -(r : ZMod q) := by
            have : HMod.hMod r q + (q - HMod.hMod r q) = q := by
              have := Nat.mod_lt r hq; omega
            have := congr_arg (Nat.cast (R := ZMod q)) this
            push_cast at this
            rw [ZMod.natCast_mod, ZMod.natCast_self] at this
            linear_combination this
          push_cast; rw [hrmod]; ring
        have := congr_arg ZMod.val hz
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hilt] at this
      by_cases hjp_lt1 : jp < q - 1
      · have hsing : (Finset.Ico r (q + r - 1)).filter (fun x => HMod.hMod x q = i) = {jp + r} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hmod⟩
            have hz : ((x - r : ℕ) : ZMod q) = (jp : ZMod q) := by
              have h1 : ((x - r : ℕ) : ZMod q) + (r : ZMod q) = (i : ZMod q) := by
                have hx_eq : x - r + r = x := Nat.sub_add_cancel hx.1
                rw [show ((x - r : ℕ) : ZMod q) + (r : ZMod q) = ((x : ℕ) : ZMod q) by
                  rw [← Nat.cast_add, hx_eq]]
                rw [← ZMod.natCast_mod x q]
                exact congr_arg (Nat.cast (R := ZMod q)) hmod
              have h2 : (jp : ZMod q) + (r : ZMod q) = (i : ZMod q) := by
                rw [show (jp : ZMod q) + (r : ZMod q) = ((jp + r : ℕ) : ZMod q) by push_cast; rfl,
                  ← ZMod.natCast_mod]
                exact congr_arg (Nat.cast (R := ZMod q)) hjp_mod
              exact add_right_cancel (h1.trans h2.symm)
            have hval := congr_arg ZMod.val hz
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt hjp_lt] at hval
            omega
          · rintro rfl; exact ⟨⟨by omega, by omega⟩, hjp_mod⟩
        rw [hsing, Finset.sum_singleton]
        dsimp only [f]
        rw [ite_eq_right (by omega : ¬ jp + r < q - 1), ite_eq_right (by omega : ¬ jp + r < r),
          show jp + r - r = jp by omega]
        have hstep_idx := hidx_succ jp hjp_lt1
        rw [hjp_mod] at hstep_idx
        have hjp_pos : 0 < idxOf jp := by
          have : idxOf jp ≠ 0 := fun h => by have := (hidx_zero_iff jp hjp_lt).mp h; omega
          omega
        have hjp_ltq := hidx_lt jp
        by_cases hlast : idxOf jp = q - 1
        · have hi0 : idxOf i = 0 := by rw [hstep_idx, hlast, show q - 1 + 1 = q by omega, Nat.mod_self]
          have hposLi : posL i = 0 := by dsimp only [posL]; exact ite_eq_left hi0
          rw [hposLi, ite_eq_left (by omega : 0 < 2 * q - 2)]
          congr 1; omega
        · have hi_eq : idxOf i = idxOf jp + 1 := by
            rw [hstep_idx, Nat.mod_eq_of_lt (by omega)]
          have hi_ne0 : idxOf i ≠ 0 := by omega
          have hposLi : posL i = 2 * (q - idxOf i) := by dsimp only [posL]; exact ite_eq_right hi_ne0
          rw [hposLi, ite_eq_left (by omega : 2 * (q - idxOf i) < 2 * q - 2)]
          congr 1; omega
      · have hemp : (Finset.Ico r (q + r - 1)).filter (fun x => HMod.hMod x q = i) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
          rintro ⟨hx, hmod⟩
          have hz : ((x - r : ℕ) : ZMod q) = (jp : ZMod q) := by
            have h1 : ((x - r : ℕ) : ZMod q) + (r : ZMod q) = (i : ZMod q) := by
              have hx_eq : x - r + r = x := Nat.sub_add_cancel hx.1
              rw [show ((x - r : ℕ) : ZMod q) + (r : ZMod q) = ((x : ℕ) : ZMod q) by
                rw [← Nat.cast_add, hx_eq], ← ZMod.natCast_mod x q]
              exact congr_arg (Nat.cast (R := ZMod q)) hmod
            have h2 : (jp : ZMod q) + (r : ZMod q) = (i : ZMod q) := by
              rw [show (jp : ZMod q) + (r : ZMod q) = ((jp + r : ℕ) : ZMod q) by rw [← Nat.cast_add],
                ← ZMod.natCast_mod (jp + r) q]
              exact congr_arg (Nat.cast (R := ZMod q)) hjp_mod
            exact add_right_cancel (h1.trans h2.symm)
          have hval := congr_arg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hjp_lt] at hval
          omega
        rw [hemp, Finset.sum_empty]
        have hjp_eq : jp = q - 1 := by omega
        have hnot_lt_b : ¬ posL i < 2 * q - 2 := by
          by_cases hq1 : q = 1
          · subst hq1; simp
          · have hq_gt1 : 1 < q := by omega
            have hi_idx1 : idxOf i = 1 := by
              have h2 : (i : ZMod q) = ((q - 1 : ℕ) : ZMod q) + (1 : ZMod q) * (r : ZMod q) := by
                rw [← hjp_eq]
                have : (i : ZMod q) = ((jp + r : ℕ) : ZMod q) := by
                  rw [← ZMod.natCast_mod (jp + r) q]; exact congr_arg (Nat.cast (R := ZMod q)) hjp_mod.symm
                rw [this]; push_cast; ring
              dsimp only [idxOf]
              rw [h2]
              have hsimp : (((q - 1 : ℕ) : ZMod q) + (1 : ZMod q) * (r : ZMod q) - ((q - 1 : ℕ) : ZMod q)) * (↑ur⁻¹ : ZMod q) = 1 := by
                rw [← hur]; simp [mul_assoc]
              have : (1 : ZMod q).val = 1 := by
                rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hq_gt1]
              rw [hsimp, this]
            have hposLi : posL i = 2 * (q - 1) := by dsimp only [posL]; rw [ite_eq_right (by omega : idxOf i ≠ 0), hi_idx1]
            rw [hposLi]; omega
        rw [ite_eq_right hnot_lt_b]
    -- Combine S1 + S2 + S3 using hsgn_cancel!
    rw [hS1, hS2, hS3]
    have hcore_eq :
        (if 0 < posL i then sgn (posL i - 1) else 0) +
        (if posL i < 2 * q - 2 then sgn (posL i) else 0) =
        (if posL i = pu ∧ pu < pv then 1 else 0) + (if posL i = pv ∧ pu < pv then sgnEnd else 0) := by
      by_cases hp0 : posL i = 0
      · rw [hp0]
        by_cases hpu0 : pu = 0
        · by_cases hlt : pu < pv
          · have h2q : 0 < 2 * q - 2 := by omega
            have h0s : sgn 0 = 1 := by
              dsimp only [sgn]
              rw [ite_eq_left ⟨by omega, by omega⟩, hpu0, Nat.sub_zero, ite_eq_left ⟨0, rfl⟩]
            have hne_pv : 0 ≠ pv := by omega
            rw [ite_eq_left h2q, ite_eq_right (Nat.not_lt_zero _), zero_add, h0s,
              ite_eq_left ⟨hpu0.symm, hlt⟩, ite_eq_right (fun h => hne_pv h.1), add_zero]
          · have h0s : sgn 0 = 0 := by
              dsimp only [sgn]; rw [ite_eq_right (by omega : ¬ (pu ≤ 0 ∧ 0 < pv))]
            rw [ite_eq_right (Nat.not_lt_zero _), zero_add,
              ite_eq_right (fun h : 0 = pu ∧ pu < pv => hlt h.2),
              ite_eq_right (fun h : 0 = pv ∧ pu < pv => hlt h.2), add_zero]
            split_ifs <;> simp [h0s]
        · have : sgn 0 = 0 := by simp [sgn]; omega
          simp [this, Ne.symm hpu0, show 0 ≠ pv by omega]
      · have hpos : 0 < posL i := Nat.pos_of_ne_zero hp0
        rw [if_pos hpos, add_comm]
        exact hsgn_cancel (posL i) hpos
    have hposL_even : Even (posL i) := by
      dsimp only [posL]; split_ifs
      · exact ⟨0, by omega⟩
      · exact ⟨q - idxOf i, by omega⟩
    have hposL_inj : ∀ i' < q, posL i' = posL i → i' = i := by
      intro i' hi' heq
      dsimp only [posL] at heq
      by_cases h1 : idxOf i' = 0 <;> by_cases h2 : idxOf i = 0
      · exact hidx_inj i' hi' i hilt (by omega)
      · rw [if_pos h1, if_neg h2] at heq; have := hidx_lt i; omega
      · rw [if_neg h1, if_pos h2] at heq; have := hidx_lt i'; omega
      · rw [if_neg h1, if_neg h2] at heq; have := hidx_lt i'; have := hidx_lt i
        exact hidx_inj i' hi' i hilt (by omega)
    have hanc_eq_L : ∀ w ∈ V, w ≠ Sum.inl i →
        (posL i = anchor w ↔
          w = Sum.inr (rval w) ∧ q - 1 ≤ rval w ∧ rval w < r ∧ HMod.hMod (rval w) q = i) := by
      intro w hw hwne
      have hwlt := hv_mem w hw
      cases w with
      | inl i' =>
        simp only [anchor, reduceCtorEq, false_and, iff_false]
        intro heq; exact hwne (congr_arg Sum.inl (hposL_inj i' hwlt heq.symm))
      | inr j' =>
        simp only [anchor, rval, true_and]
        by_cases hjlt : j' < q - 1
        · rw [if_pos hjlt]
          have hodd : ¬ Even (posR j') := by
            dsimp only [posR]
            have := hidx_lt j'
            have : j' ≠ q - 1 := by omega
            have hne0 : idxOf j' ≠ 0 := fun h => by have := (hidx_zero_iff j' (by omega)).mp h; omega
            intro ⟨t, ht⟩; omega
          constructor
          · intro heq; rw [heq] at hposL_even; exact absurd hposL_even hodd
          · rintro ⟨hge, _, _⟩; omega
        · rw [if_neg hjlt]
          constructor
          · intro heq
            exact ⟨by omega, hwlt, hposL_inj (HMod.hMod j' q) (Nat.mod_lt _ hq) heq.symm⟩
          · rintro ⟨_, _, hmod⟩; rw [hmod]
    have hu_eq : (posL i = pu) ↔
        (u = Sum.inr (rval u) ∧ q - 1 ≤ rval u ∧ rval u < r ∧ HMod.hMod (rval u) q = i) :=
      hanc_eq_L u huV hiu
    have hv_eq : (posL i = pv) ↔
        (v = Sum.inr (rval v) ∧ q - 1 ≤ rval v ∧ rval v < r ∧ HMod.hMod (rval v) q = i) :=
      hanc_eq_L v hvV hiv
    by_cases hp : pu = pv
    · have hcore0 : (if posL i = pu ∧ pu < pv then (1 : ℤ) else 0) +
          (if posL i = pv ∧ pu < pv then sgnEnd else 0) = 0 := by simp [hp]
      have hcore0' : (if 0 < posL i then sgn (posL i - 1) else 0) +
          (if posL i < 2 * q - 2 then sgn (posL i) else 0) = 0 := by linarith
      have hleaf0 :
          (if u = Sum.inr (rval u) ∧ q - 1 ≤ rval u ∧ rval u < r ∧ HMod.hMod (rval u) q = i
            then (if pu = pv then (1 : ℤ) else -1) else 0) +
          (if v = Sum.inr (rval v) ∧ q - 1 ≤ rval v ∧ rval v < r ∧ HMod.hMod (rval v) q = i
            then (if pu = pv then (-1 : ℤ) else -sgnEnd) else 0) = 0 := by
        simp only [← hu_eq, ← hv_eq, hp, ite_true]
        by_cases he : posL i = pv <;> simp [he]
      linarith
    · have hlt : pu < pv := lt_of_le_of_ne hap hp
      have hleaf_c :
          (if u = Sum.inr (rval u) ∧ q - 1 ≤ rval u ∧ rval u < r ∧ HMod.hMod (rval u) q = i
            then (if pu = pv then (1 : ℤ) else -1) else 0) +
          (if v = Sum.inr (rval v) ∧ q - 1 ≤ rval v ∧ rval v < r ∧ HMod.hMod (rval v) q = i
            then (if pu = pv then (-1 : ℤ) else -sgnEnd) else 0) =
          -((if posL i = pu ∧ pu < pv then (1 : ℤ) else 0) +
            (if posL i = pv ∧ pu < pv then sgnEnd else 0)) := by
        simp only [← hu_eq, ← hv_eq, hp, ite_false]
        by_cases h1 : posL i = pu
        · by_cases h2 : posL i = pv
          · omega
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨h1, hlt⟩, ite_eq_right (fun h => h2 h.1)]; ring
        · by_cases h2 : posL i = pv
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 h.1), ite_eq_left ⟨h2, hlt⟩]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)]; ring
      linarith
  · -- Mod r bins outside F:
    intro j hj
    have hjlt : j < r := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
    have hjF : j ∉ F := (Finset.mem_sdiff.mp hj).2
    have hju : u ≠ Sum.inr j := fun h => hjF (by
      rw [h] at huV
      rcases Finset.mem_union.mp huV with h1 | h2
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; cases heq
      · obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp h2; cases heq; exact hj')
    have hjv : v ≠ Sum.inr j := fun h => hjF (by
      rw [h] at hvV
      rcases Finset.mem_union.mp hvV with h1 | h2
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; cases heq
      · obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp h2; cases heq; exact hj')
    suffices h0 : ((A.filter fun x => HMod.hMod x r = j).card : ℤ) -
        ((B.filter fun x => HMod.hMod x r = j).card : ℤ) = 0 by omega
    rw [hsum_f]
    by_cases hlt : j < q - 1
    · have hfib : (Finset.range (q + r - 1)).filter (fun x => HMod.hMod x r = j) = {j, j + r} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hmod⟩
          have hdiv : x / r < 2 := Nat.div_lt_of_lt_mul (by omega)
          have hdm : r * (x / r) + HMod.hMod x r = x := Nat.div_add_mod x r
          by_cases h0 : x / r = 0
          · left; rw [h0, mul_zero, zero_add] at hdm; omega
          · right; have h1 : x / r = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hdiv) (Nat.pos_of_ne_zero h0)
            rw [h1, mul_one] at hdm; omega
        · rintro (rfl | rfl)
          · exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
          · exact ⟨by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩
      rw [hfib, Finset.sum_pair (by omega)]
      dsimp only [f]
      rw [ite_eq_left hlt, ite_eq_right (by omega : ¬ j + r < q - 1),
        ite_eq_right (by omega : ¬ j + r < r), show j + r - r = j by omega]
      have hj_ne0 : idxOf j ≠ 0 := fun h => by have := (hidx_zero_iff j (by omega)).mp h; omega
      have hpos_pos : 0 < posR j := by dsimp only [posR]; have := hidx_lt j; omega
      have hanc_ne_R : ∀ w ∈ V, w ≠ Sum.inr j → posR j ≠ anchor w := by
        intro w hw hwne heq
        have hwlt := hv_mem w hw
        have hodd : ¬ Even (posR j) := by
          dsimp only [posR]; have := hidx_lt j; intro ⟨t, ht⟩; omega
        cases w with
        | inl i' =>
          apply hodd; rw [heq]; dsimp only [anchor, posL]; split_ifs
          · exact ⟨0, by omega⟩
          · exact ⟨q - idxOf i', by omega⟩
        | inr j' =>
          dsimp only [anchor] at heq
          by_cases hj'lt : j' < q - 1
          · rw [if_pos hj'lt] at heq
            dsimp only [posR] at heq
            have hj1 := hidx_lt j; have hj2 := hidx_lt j'
            have := hidx_inj j (by omega) j' (by omega) (by omega)
            exact hwne (congr_arg Sum.inr this.symm)
          · rw [if_neg hj'lt] at heq
            apply hodd; rw [heq]; dsimp only [posL]; split_ifs
            · exact ⟨0, by omega⟩
            · exact ⟨q - idxOf (HMod.hMod j' q), by omega⟩
      have hne_u : posR j ≠ pu := hanc_ne_R u huV hju
      have hne_v : posR j ≠ pv := hanc_ne_R v hvV hjv
      have := hsgn_cancel (posR j) hpos_pos
      have hj_lt_b : posR j < 2 * q - 2 := by
        dsimp only [posR]; have := hidx_lt j; omega
      rw [if_pos hj_lt_b] at this
      have heq1 : posR j = 2 * (q - idxOf j) - 1 := rfl
      have heq2 : posR j - 1 = 2 * (q - idxOf j) - 2 := by omega
      have hne_u' : 2 * (q - idxOf j) - 1 ≠ pu := heq1 ▸ hne_u
      have hne_v' : 2 * (q - idxOf j) - 1 ≠ pv := heq1 ▸ hne_v
      rw [heq1, heq2] at this
      rw [this, ite_eq_right (fun h => hne_u' h.1), ite_eq_right (fun h => hne_v' h.1), add_zero]
    · have hfib : (Finset.range (q + r - 1)).filter (fun x => HMod.hMod x r = j) = {j} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hmod⟩
          have hdiv : x / r < 2 := Nat.div_lt_of_lt_mul (by omega)
          have hdm : r * (x / r) + HMod.hMod x r = x := Nat.div_add_mod x r
          by_cases h0 : x / r = 0
          · rw [h0, mul_zero, zero_add] at hdm; omega
          · have h1 : x / r = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hdiv) (Nat.pos_of_ne_zero h0)
            rw [h1, mul_one] at hdm; omega
        · rintro rfl; exact ⟨by omega, Nat.mod_eq_of_lt hjlt⟩
      rw [hfib, Finset.sum_singleton]
      dsimp only [f]
      rw [ite_eq_right hlt, ite_eq_left hjlt]
      simp [hju, hjv]

theorem Conjectures.Goldbach.Hpz72vErasures : (by
  classical
  exact
    ∀ (q r : ℕ), 0 < q → q < r →
      let d := Nat.gcd q r
      let I := Finset.range (q+r-d)
      let H := fun (A : Finset ℕ) (m i : ℕ) => (A.filter fun x => x % m = i).card
      ∀ E F : Finset ℕ, E ⊆ Finset.range q → F ⊆ Finset.range r →
        ((∀ A ⊆ I, ∀ B ⊆ I,
          (∀ i ∈ Finset.range q \ E, H A q i = H B q i) →
          (∀ i ∈ Finset.range r \ F, H A r i = H B r i) → A = B) ↔
        (∀ c < d, H E d c + H F d c ≤ 1))) := by
  classical
  intro q r hq hqr d I H E F hE hF
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hq
  let q' := q / d
  let r' := r / d
  have hq_eq : q = d * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  have hr_eq : r = d * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
  have hq'_pos : 0 < q' := by
    by_contra h0; push Not at h0
    have : q' = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, mul_zero] at hq_eq; omega
  have hq'r' : q' < r' := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left d hle
    omega
  have hcop : Nat.Coprime q' r' := by
    rw [Nat.Coprime]
    have h1 : d * Nat.gcd q' r' = Nat.gcd (d * q') (d * r') := (Nat.gcd_mul_left d q' r').symm
    rw [← hq_eq, ← hr_eq] at h1
    change d * Nat.gcd q' r' = d at h1
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
  constructor
  · intro hinj c hc
    by_contra hgt
    push Not at hgt
    let Ec := (Finset.range q').filter (fun i => c + d * i ∈ E)
    let Fc := (Finset.range r').filter (fun j => c + d * j ∈ F)
    have hEc_card : Ec.card = H E d c := by
      dsimp only [H]
      refine Finset.card_bij (fun i _ => c + d * i) ?_ ?_ ?_
      · intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      · intro i1 _ i2 _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
      · intro x hx
        have hxE := (Finset.mem_filter.mp hx).1
        have hmod := (Finset.mem_filter.mp hx).2
        have hxlt := Finset.mem_range.mp (hE hxE)
        have hdm : d * (x / d) + HMod.hMod x d = x := Nat.div_add_mod x d
        refine ⟨x / d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · exact Nat.div_lt_of_lt_mul (by omega)
        · rwa [show c + d * (x / d) = x by omega]
        · omega
    have hFc_card : Fc.card = H F d c := by
      dsimp only [H]
      refine Finset.card_bij (fun j _ => c + d * j) ?_ ?_ ?_
      · intro j hj
        have hmem := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      · intro j1 _ j2 _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
      · intro x hx
        have hxF := (Finset.mem_filter.mp hx).1
        have hmod := (Finset.mem_filter.mp hx).2
        have hxlt := Finset.mem_range.mp (hF hxF)
        have hdm : d * (x / d) + HMod.hMod x d = x := Nat.div_add_mod x d
        refine ⟨x / d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · exact Nat.div_lt_of_lt_mul (by omega)
        · rwa [show c + d * (x / d) = x by omega]
        · omega
    obtain ⟨A', hA'sub, B', hB'sub, hne', hA'q, hA'r⟩ :=
      coprime_witness_two hq'_pos hq'r' hcop Ec Fc (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (by omega)
    let A := A'.image (fun y => c + d * y)
    let B := B'.image (fun y => c + d * y)
    have hAsub : A ⊆ I := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hylt := Finset.mem_range.mp (hA'sub hy)
      refine Finset.mem_range.mpr ?_
      have : d * (q' + r' - 1) = q + r - d := by
        rw [hq_eq, hr_eq, ← Nat.mul_add, Nat.mul_sub_left_distrib, mul_one]
      have : d * (y + 1) ≤ d * (q' + r' - 1) := Nat.mul_le_mul_left d (by omega)
      have : d * y + d ≤ q + r - d := by nlinarith
      omega
    have hBsub : B ⊆ I := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hylt := Finset.mem_range.mp (hB'sub hy)
      refine Finset.mem_range.mpr ?_
      have : d * (q' + r' - 1) = q + r - d := by
        rw [hq_eq, hr_eq, ← Nat.mul_add, Nat.mul_sub_left_distrib, mul_one]
      have : d * (y + 1) ≤ d * (q' + r' - 1) := Nat.mul_le_mul_left d (by omega)
      have : d * y + d ≤ q + r - d := by nlinarith
      omega
    have hcard_img : ∀ (S : Finset ℕ) (m m' i : ℕ), m = d * m' → 0 < m' →
        H (S.image (fun y => c + d * y)) m i =
        if HMod.hMod i d = c then (S.filter fun y => HMod.hMod y m' = i / d).card else 0 := by
      intro S m m' i hm hm'
      dsimp only [H]
      by_cases hmod : HMod.hMod i d = c
      · rw [ite_eq_left hmod]
        refine Finset.card_bij (fun x _ => (x - c) / d) ?_ ?_ ?_
        · intro x hx
          have hxf := Finset.mem_filter.mp hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxf.1
          have hxm := hxf.2
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · have : (c + d * y - c) / d = y := by
              rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hd_pos]
            rwa [this]
          · have h1 : (c + d * y - c) / d = y := by
              rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hd_pos]
            rw [h1]
            have hcdm : c < d * m' := by nlinarith
            have h2 : HMod.hMod (c + d * y) (d * m') = c + d * HMod.hMod y m' := by
              rw [Nat.add_mod_of_add_mod_lt]
              · rw [Nat.mod_eq_of_lt hcdm, Nat.mul_mod_mul_left]
              · rw [Nat.mod_eq_of_lt hcdm, Nat.mul_mod_mul_left]
                have := Nat.mod_lt y hm'
                nlinarith
            rw [hm] at hxm
            have h3 := hxm.symm.trans h2
            have h4 : i = c + d * (i / d) := by
              have hdm : d * (i / d) + HMod.hMod i d = i := Nat.div_add_mod i d; omega
            have := Nat.eq_of_mul_eq_mul_left hd_pos (by omega : d * (i / d) = d * HMod.hMod y m')
            exact this.symm
        · intro x1 hx1 x2 hx2 heq
          obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx1).1
          obtain ⟨y2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx2).1
          have h1 : (c + d * y1 - c) / d = y1 := by
            rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hd_pos]
          have h2 : (c + d * y2 - c) / d = y2 := by
            rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hd_pos]
          rw [h1, h2] at heq; rw [heq]
        · intro y hy
          obtain ⟨hyS, hym⟩ := Finset.mem_filter.mp hy
          refine ⟨c + d * y, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hyS, rfl⟩, ?_⟩, ?_⟩
          · have hcdm : c < d * m' := by nlinarith
            rw [hm, Nat.add_mod_of_add_mod_lt]
            · rw [Nat.mod_eq_of_lt hcdm, Nat.mul_mod_mul_left, hym]
              have hdm : d * (i / d) + HMod.hMod i d = i := Nat.div_add_mod i d; omega
            · rw [Nat.mod_eq_of_lt hcdm, Nat.mul_mod_mul_left, hym]
              have hdm : d * (i / d) + HMod.hMod i d = i := Nat.div_add_mod i d
              have := Nat.mod_lt y hm'
              nlinarith
          · rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hd_pos]
      · rw [ite_eq_right hmod]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => ?_)
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        intro hxm
        apply hmod
        rw [← hxm, hm, Nat.mod_mod_of_dvd _ (dvd_mul_right d m'), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hc]
    have hAB_eq := hinj A hAsub B hBsub ?_ ?_
    · apply hne'
      ext y
      constructor
      · intro hy
        have : c + d * y ∈ B := hAB_eq ▸ Finset.mem_image.mpr ⟨y, hy, rfl⟩
        obtain ⟨y', hy', heq⟩ := Finset.mem_image.mp this
        have := Nat.eq_of_mul_eq_mul_left hd_pos (by omega : d * y' = d * y)
        rwa [← this]
      · intro hy
        have : c + d * y ∈ A := hAB_eq.symm ▸ Finset.mem_image.mpr ⟨y, hy, rfl⟩
        obtain ⟨y', hy', heq⟩ := Finset.mem_image.mp this
        have := Nat.eq_of_mul_eq_mul_left hd_pos (by omega : d * y' = d * y)
        rwa [← this]
    · intro i hi
      rw [hcard_img A' q q' i hq_eq hq'_pos, hcard_img B' q q' i hq_eq hq'_pos]
      split_ifs with hmod
      · have hilt := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
        have hiE := (Finset.mem_sdiff.mp hi).2
        refine hA'q (i / d) (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)), ?_⟩)
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        have hdm : d * (i / d) + HMod.hMod i d = i := Nat.div_add_mod i d
        rw [show c + d * (i / d) = i by omega] at this
        exact hiE this
      · rfl
    · intro j hj
      rw [hcard_img A' r r' j hr_eq (by omega), hcard_img B' r r' j hr_eq (by omega)]
      split_ifs with hmod
      · have hjlt := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
        have hjF := (Finset.mem_sdiff.mp hj).2
        refine hA'r (j / d) (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)), ?_⟩)
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        have hdm : d * (j / d) + HMod.hMod j d = j := Nat.div_add_mod j d
        rw [show c + d * (j / d) = j by omega] at this
        exact hjF this
      · rfl
  · intro hcap A hA B hB hAq hAr
    let f : ℕ → ℤ := fun x => (if x ∈ A then 1 else 0) - (if x ∈ B then 1 else 0)
    have hsum_eq : ∀ (m i : ℕ),
        (∑ x ∈ I.filter (fun x => HMod.hMod x m = i), f x) =
        (H A m i : ℤ) - (H B m i : ℤ) := by
      intro m i
      dsimp only [f, H]
      rw [Finset.sum_sub_distrib]
      have hA_eq : ∑ x ∈ I.filter (fun x => HMod.hMod x m = i), (if x ∈ A then (1 : ℤ) else 0) =
          ((A.filter fun x => HMod.hMod x m = i).card : ℤ) := by
        rw [← Finset.sum_filter]
        have : (I.filter (fun x => HMod.hMod x m = i)).filter (fun x => x ∈ A) =
            A.filter (fun x => HMod.hMod x m = i) := by
          ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hm⟩, ha⟩ => ⟨ha, hm⟩, fun ⟨ha, hm⟩ => ⟨⟨hA ha, hm⟩, ha⟩⟩
        rw [this]; simp
      have hB_eq : ∑ x ∈ I.filter (fun x => HMod.hMod x m = i), (if x ∈ B then (1 : ℤ) else 0) =
          ((B.filter fun x => HMod.hMod x m = i).card : ℤ) := by
        rw [← Finset.sum_filter]
        have : (I.filter (fun x => HMod.hMod x m = i)).filter (fun x => x ∈ B) =
            B.filter (fun x => HMod.hMod x m = i) := by
          ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hm⟩, hb⟩ => ⟨hb, hm⟩, fun ⟨hb, hm⟩ => ⟨⟨hB hb, hm⟩, hb⟩⟩
        rw [this]; simp
      rw [hA_eq, hB_eq]
    have hfib_zero : ∀ c < d,
        let fc : ℕ → ℤ := fun y => f (c + d * y)
        (∀ i < q', (∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y q' = i), fc y) = 0) ∧
        (∀ j < r', (∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y r' = j), fc y) = 0) := by
      intro c hc fc
      have hcdm_helper : ∀ m' : ℕ, 0 < m' → c < d * m' := fun m' hm' =>
        calc c < d := hc
          _ = d * 1 := (mul_one d).symm
          _ ≤ d * m' := Nat.mul_le_mul_left d hm'
      have hbij : ∀ (m m' : ℕ), m = d * m' → 0 < m' → ∀ i < m',
          (∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y m' = i), fc y) =
          ∑ x ∈ I.filter (fun x => HMod.hMod x m = c + d * i), f x := by
        intro m m' hm hm' i hi
        have hcdm : c < d * m' := hcdm_helper m' hm'
        refine Finset.sum_bij (fun y _ => c + d * y) ?_ ?_ ?_ ?_
        · intro y hy
          have hylt := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
          have hym := (Finset.mem_filter.mp hy).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have : d * (q' + r' - 1) = q + r - d := by
              rw [hq_eq, hr_eq, ← Nat.mul_add, Nat.mul_sub_left_distrib, mul_one]
            have hle : d * (y + 1) ≤ d * (q' + r' - 1) := Nat.mul_le_mul_left d (by omega)
            have hexp : d * (y + 1) = d * y + d := by ring
            omega
          · rw [hm, Nat.add_mod_of_add_mod_lt]
            · rw [Nat.mod_eq_of_lt hcdm, Nat.mul_mod_mul_left, hym]
            · rw [Nat.mod_eq_of_lt hcdm, Nat.mul_mod_mul_left, hym]
              calc c + d * i < d + d * i := Nat.add_lt_add_right hc _
                _ = d * (i + 1) := by ring
                _ ≤ d * m' := Nat.mul_le_mul_left d hi
        · intro y1 _ y2 _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
        · intro x hx
          have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
          have hxm := (Finset.mem_filter.mp hx).2
          have hmod_d : HMod.hMod x d = c := by
            rw [← Nat.mod_mod_of_dvd x (dvd_mul_right d m'), ← hm, hxm,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
          have hdm : d * (x / d) + HMod.hMod x d = x := Nat.div_add_mod x d
          refine ⟨x / d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, by omega⟩
          · have : d * (q' + r' - 1) = q + r - d := by
              rw [hq_eq, hr_eq, ← Nat.mul_add, Nat.mul_sub_left_distrib, mul_one]
            exact Nat.div_lt_of_lt_mul (by omega)
          · have h2 : HMod.hMod x (d * m') = c + d * HMod.hMod (x / d) m' := by
              conv_lhs => rw [show x = c + d * (x / d) by omega]
              rw [Nat.add_mod_of_add_mod_lt]
              · rw [Nat.mod_eq_of_lt hcdm, Nat.mul_mod_mul_left]
              · rw [Nat.mod_eq_of_lt hcdm, Nat.mul_mod_mul_left]
                have hlt := Nat.mod_lt (x / d) hm'
                calc c + d * HMod.hMod (x / d) m' < d + d * HMod.hMod (x / d) m' := Nat.add_lt_add_right hc _
                  _ = d * (HMod.hMod (x / d) m' + 1) := by ring
                  _ ≤ d * m' := Nat.mul_le_mul_left d hlt
            rw [hm] at hxm
            exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
        · intro _ _; rfl
      have hEc_card : ((Finset.range q').filter (fun i => c + d * i ∈ E)).card = H E d c := by
        dsimp only [H]
        refine Finset.card_bij (fun i _ => c + d * i) ?_ ?_ ?_
        · intro i hi
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ?_⟩
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
        · intro i1 _ i2 _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
        · intro x hx
          have hxE := (Finset.mem_filter.mp hx).1
          have hmod := (Finset.mem_filter.mp hx).2
          have hxlt := Finset.mem_range.mp (hE hxE)
          have hdm : d * (x / d) + HMod.hMod x d = x := Nat.div_add_mod x d
          exact ⟨x / d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)),
            by rwa [show c + d * (x / d) = x by omega]⟩, by omega⟩
      have hFc_card : ((Finset.range r').filter (fun j => c + d * j ∈ F)).card = H F d c := by
        dsimp only [H]
        refine Finset.card_bij (fun j _ => c + d * j) ?_ ?_ ?_
        · intro j hj
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, ?_⟩
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
        · intro j1 _ j2 _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
        · intro x hx
          have hxF := (Finset.mem_filter.mp hx).1
          have hmod := (Finset.mem_filter.mp hx).2
          have hxlt := Finset.mem_range.mp (hF hxF)
          have hdm : d * (x / d) + HMod.hMod x d = x := Nat.div_add_mod x d
          exact ⟨x / d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)),
            by rwa [show c + d * (x / d) = x by omega]⟩, by omega⟩
      have hcap_c : ((Finset.range q').filter (fun i => c + d * i ∈ E)).card +
          ((Finset.range r').filter (fun j => c + d * j ∈ F)).card ≤ 1 := by
        rw [hEc_card, hFc_card]; exact hcap c hc
      have hq_ok : ∀ i < q', c + d * i ∉ E →
          (∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y q' = i), fc y) = 0 := by
        intro i hi hnot
        rw [hbij q q' hq_eq hq'_pos i hi, hsum_eq]
        have heq := hAq (c + d * i) (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by nlinarith), hnot⟩)
        rw [heq, sub_self]
      have hr_ok : ∀ j < r', c + d * j ∉ F →
          (∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y r' = j), fc y) = 0 := by
        intro j hj hnot
        rw [hbij r r' hr_eq (by omega) j hj, hsum_eq]
        have heq := hAr (c + d * j) (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by nlinarith), hnot⟩)
        rw [heq, sub_self]
      have hsum_q_eq_r :
          (∑ i ∈ Finset.range q', ∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y q' = i), fc y) =
          (∑ j ∈ Finset.range r', ∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y r' = j), fc y) := by
        rw [Finset.sum_fiberwise_of_maps_to (s := Finset.range (q' + r' - 1)) (t := Finset.range q')
              (g := fun y => HMod.hMod y q') (fun y _ => Finset.mem_range.mpr (Nat.mod_lt y hq'_pos)),
            Finset.sum_fiberwise_of_maps_to (s := Finset.range (q' + r' - 1)) (t := Finset.range r')
              (g := fun y => HMod.hMod y r') (fun y _ => Finset.mem_range.mpr (Nat.mod_lt y (by omega)))]
      by_cases hE0 : ((Finset.range q').filter (fun i => c + d * i ∈ E)).card = 0
      · have hq_all : ∀ i < q',
            (∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y q' = i), fc y) = 0 := by
          intro i hi
          apply hq_ok i hi
          intro hmem
          have : 0 < ((Finset.range q').filter (fun i => c + d * i ∈ E)).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hmem⟩⟩
          omega
        refine ⟨hq_all, fun j hj => ?_⟩
        by_cases hjF : c + d * j ∈ F
        · have hj_uniq : ∀ j' < r', c + d * j' ∈ F → j' = j := by
            intro j' hj' hmem'
            by_contra hne
            have : 2 ≤ ((Finset.range r').filter (fun j => c + d * j ∈ F)).card := by
              have hsub : {j, j'} ⊆ (Finset.range r').filter (fun j => c + d * j ∈ F) := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjF⟩
                · rw [Finset.mem_singleton.mp hx']
                  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', hmem'⟩
              calc 2 = ({j, j'} : Finset ℕ).card := (Finset.card_pair (Ne.symm hne)).symm
                _ ≤ _ := Finset.card_le_card hsub
            omega
          have htot : (∑ j' ∈ Finset.range r', ∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y r' = j'), fc y) = 0 := by
            rw [← hsum_q_eq_r]
            exact Finset.sum_eq_zero fun i hi => hq_all i (Finset.mem_range.mp hi)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)] at htot
          have hrest : ∑ j' ∈ (Finset.range r').erase j,
              ∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y r' = j'), fc y = 0 := by
            refine Finset.sum_eq_zero fun j' hj' => ?_
            have hne := (Finset.mem_erase.mp hj').1
            have hj'lt := Finset.mem_range.mp (Finset.mem_erase.mp hj').2
            exact hr_ok j' hj'lt (fun hm => hne (hj_uniq j' hj'lt hm))
          linarith
        · exact hr_ok j hj hjF
      · have hF0 : ((Finset.range r').filter (fun j => c + d * j ∈ F)).card = 0 := by omega
        have hr_all : ∀ j < r',
            (∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y r' = j), fc y) = 0 := by
          intro j hj
          apply hr_ok j hj
          intro hmem
          have : 0 < ((Finset.range r').filter (fun j => c + d * j ∈ F)).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hmem⟩⟩
          omega
        refine ⟨fun i hi => ?_, hr_all⟩
        by_cases hiE : c + d * i ∈ E
        · have hi_uniq : ∀ i' < q', c + d * i' ∈ E → i' = i := by
            intro i' hi' hmem'
            by_contra hne
            have : 2 ≤ ((Finset.range q').filter (fun i => c + d * i ∈ E)).card := by
              have hsub : {i, i'} ⊆ (Finset.range q').filter (fun i => c + d * i ∈ E) := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hiE⟩
                · rw [Finset.mem_singleton.mp hx']
                  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', hmem'⟩
              calc 2 = ({i, i'} : Finset ℕ).card := (Finset.card_pair (Ne.symm hne)).symm
                _ ≤ _ := Finset.card_le_card hsub
            omega
          have htot : (∑ i' ∈ Finset.range q', ∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y q' = i'), fc y) = 0 := by
            rw [hsum_q_eq_r]
            exact Finset.sum_eq_zero fun j hj => hr_all j (Finset.mem_range.mp hj)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi)] at htot
          have hrest : ∑ i' ∈ (Finset.range q').erase i,
              ∑ y ∈ (Finset.range (q' + r' - 1)).filter (fun y => HMod.hMod y q' = i'), fc y = 0 := by
            refine Finset.sum_eq_zero fun i' hi' => ?_
            have hne := (Finset.mem_erase.mp hi').1
            have hi'lt := Finset.mem_range.mp (Finset.mem_erase.mp hi').2
            exact hq_ok i' hi'lt (fun hm => hne (hi_uniq i' hi'lt hm))
          linarith
        · exact hq_ok i hi hiE
    have hzero : ∀ x ∈ I, f x = 0 := by
      intro x hx
      have hxlt := Finset.mem_range.mp hx
      let c := HMod.hMod x d
      let y := x / d
      have hc : c < d := Nat.mod_lt x hd_pos
      have hdm : d * y + c = x := Nat.div_add_mod x d
      have hy : y < q' + r' - 1 := by
        have : d * (q' + r' - 1) = q + r - d := by
          rw [hq_eq, hr_eq, ← Nat.mul_add, Nat.mul_sub_left_distrib, mul_one]
        exact Nat.div_lt_of_lt_mul (by omega)
      obtain ⟨h1, h2⟩ := hfib_zero c hc
      have := coprime_zero_of_all_zero hq'_pos hq'r' hcop (fun y => f (c + d * y)) h1 h2 y hy
      rwa [show c + d * y = x by omega] at this
    ext x
    constructor
    · intro hxA
      have hz := hzero x (hA hxA)
      dsimp only [f] at hz
      by_contra hxB
      simp [hxA, hxB] at hz
    · intro hxB
      have hz := hzero x (hB hxB)
      dsimp only [f] at hz
      by_contra hxA
      simp [hxA, hxB] at hz
