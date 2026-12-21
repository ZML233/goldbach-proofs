import Mathlib

theorem Conjectures.Goldbach.Hpz83mSplit : (by
  classical
  exact
    ∀ (m n : ℕ) (b : Fin m → ℕ),
      let C := fun (x : Fin m → Fin n → ℝ) j => ∑ i, x i j
      let ok := fun x : Fin m → Fin n → ℝ => (∀ i j, 0 ≤ x i j) ∧
        (∀ i, ∑ j, x i j = (b i : ℝ)) ∧ ∀ j, C x j ≤ 1
      let F := fun x : Fin m → Fin n → ℝ => Finset.univ.filter fun p : Fin m × Fin n =>
        0 < x p.1 p.2 ∧ x p.1 p.2 < 1
      ∀ x, ok x → (F x).Nonempty →
        ∃ y z t, ok y ∧ ok z ∧ (0:ℝ) < t ∧ t < 1 ∧
          (∀ i j, x i j = t*y i j + (1-t)*z i j) ∧
          (F y).card < (F x).card ∧ (F z).card < (F x).card ∧
          (Finset.univ.filter fun j => C y j ≠ C z j).card ≤ 2) := by
  classical
  intro m n b C ok F x hok hFne
  rcases hok with ⟨hx_nn, hx_row, hx_col⟩
  have hx_le1 : ∀ i j, x i j ≤ 1 := by
    intro i j
    have h1 : x i j ≤ ∑ i' : Fin m, x i' j :=
      Finset.single_le_sum (fun i' _ => hx_nn i' j) (Finset.mem_univ i)
    exact le_trans h1 (hx_col j)
  have hrow_deg : ∀ i j, (i, j) ∈ F x → ∃ j', j' ≠ j ∧ (i, j') ∈ F x := by
    intro i j hij
    by_contra hno
    push Not at hno
    have hnot : ∀ j' : Fin n, j' ≠ j → x i j' = 0 ∨ x i j' = 1 := by
      intro j' hne
      have := hno j' hne
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at this
      have h0 := hx_nn i j'
      have h1 := hx_le1 i j'
      by_cases hz : x i j' = 0
      · left; exact hz
      · right
        by_contra hne1
        exact this ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 hne1⟩
    have hsum_int : ∃ k : ℕ, ∑ j' ∈ Finset.univ.erase j, x i j' = (k : ℝ) := by
      let ones := (Finset.univ.erase j).filter (fun j' => x i j' = 1)
      refine ⟨ones.card, ?_⟩
      have hsplit : ∑ j' ∈ Finset.univ.erase j, x i j' = ∑ j' ∈ ones, x i j' := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro j' hj' hno1
        have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
        rcases hnot j' hne with h0 | h1
        · exact h0
        · exfalso; exact hno1 (Finset.mem_filter.mpr ⟨hj', h1⟩)
      rw [hsplit]
      have hones : ∀ j' ∈ ones, x i j' = 1 := fun j' hj' => (Finset.mem_filter.mp hj').2
      rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := hsum_int
    have htot := hx_row i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hk] at htot
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hdiff : x i j = ((b i : ℤ) - (k : ℤ) : ℝ) := by push_cast; linarith
    have hlt1 : (0 : ℤ) < (b i : ℤ) - (k : ℤ) := by
      have : ((0 : ℤ) : ℝ) < ((b i : ℤ) - (k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hlt2 : (b i : ℤ) - (k : ℤ) < 1 := by
      have : ((b i : ℤ) - (k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hcol_leaf_zero : ∀ j i₀, (i₀, j) ∈ F x →
      (∀ i', i' ≠ i₀ → (i', j) ∉ F x) →
      ∀ i', i' ≠ i₀ → x i' j = 0 := by
    intro j i₀ hi₀ hleaf i' hne
    have h0 := hx_nn i' j
    have h1 := hx_le1 i' j
    have hnot := hleaf i' hne
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hnot
    by_contra hz
    have heq1 : x i' j = 1 := by
      by_contra hne1
      exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 hne1⟩
    have hpair : x i₀ j + x i' j ≤ ∑ i : Fin m, x i j := by
      have hsub : ({i₀, i'} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      calc x i₀ j + x i' j
          = ∑ i ∈ ({i₀, i'} : Finset (Fin m)), x i j := by
            rw [Finset.sum_insert (by simp [hne.symm]), Finset.sum_singleton]
        _ ≤ ∑ i : Fin m, x i j := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hx_nn i j)
    linarith [hx_col j]
  let adj : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Prop
    | Sum.inl i, Sum.inr j => (i, j) ∈ F x
    | Sum.inr j, Sum.inl i => (i, j) ∈ F x
    | _, _ => False
  have hadj_symm : ∀ u v, adj u v → adj v u := by
    intro u v h
    cases u <;> cases v <;> exact h
  have hadj_bip : ∀ u v, adj u v → (u.isLeft ↔ v.isRight) := by
    intro u v h
    cases u <;> cases v <;> simp [adj] at h ⊢
  let edgeDelta : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ → Fin m → Fin n → ℝ
    | Sum.inl i, Sum.inr j, s, a, b => if a = i ∧ b = j then s else 0
    | Sum.inr j, Sum.inl i, s, a, b => if a = i ∧ b = j then s else 0
    | _, _, _, _, _ => 0
  let pathDelta : ℝ → List (Fin m ⊕ Fin n) → Fin m → Fin n → ℝ :=
    fun s l => (List.rec (motive := fun _ => ℝ → Fin m → Fin n → ℝ)
      (fun _ _ _ => 0)
      (fun u rest recFn s' =>
        match rest with
        | [] => fun _ _ => 0
        | v :: _ => fun a b => edgeDelta u v s' a b + recFn (-s') a b)
      l) s
  have hpd_nil : ∀ s a b, pathDelta s [] a b = 0 := fun _ _ _ => rfl
  have hpd_one : ∀ s u a b, pathDelta s [u] a b = 0 := fun _ _ _ _ => rfl
  have hpd_cons : ∀ s u v rest a b,
      pathDelta s (u :: v :: rest) a b = edgeDelta u v s a b + pathDelta (-s) (v :: rest) a b :=
    fun _ _ _ _ _ _ => rfl
  have hsupp : ∀ l s a b, (a, b) ∉ F x → l.IsChain adj → pathDelta s l a b = 0 := by
    intro l
    induction l with
    | nil => intro s a b _ _; exact hpd_nil s a b
    | cons u rest ih =>
      cases rest with
      | nil => intro s a b _ _; exact hpd_one s u a b
      | cons v tail =>
        intro s a b hnot hch
        rw [hpd_cons]
        have hch' := (List.isChain_cons.mp hch)
        have hch1 : adj u v := hch'.1 v (by simp)
        have he : edgeDelta u v s a b = 0 := by
          cases u <;> cases v
          · rfl
          · simp only [edgeDelta]; split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; exact absurd hch1 hnot
            · rfl
          · simp only [edgeDelta]; split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; exact absurd hch1 hnot
            · rfl
          · rfl
        rw [he, ih (-s) a b hnot hch'.2, add_zero]
  have hedge_row : ∀ u v s i, adj u v →
      (∑ j : Fin n, edgeDelta u v s i j) =
      (if u = Sum.inl i then s else 0) + (if v = Sum.inl i then s else 0) := by
    intro u v s i h
    cases u with
    | inl a =>
      cases v with
      | inl _ => simp [adj] at h
      | inr b =>
        simp only [edgeDelta]
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi, Ne.symm hi]
    | inr b =>
      cases v with
      | inl a =>
        simp only [edgeDelta]
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi, Ne.symm hi]
      | inr _ => simp [adj] at h
  have hedge_col : ∀ u v s j, adj u v →
      (∑ i : Fin m, edgeDelta u v s i j) =
      (if u = Sum.inr j then s else 0) + (if v = Sum.inr j then s else 0) := by
    intro u v s j h
    cases u with
    | inl a =>
      cases v with
      | inl _ => simp [adj] at h
      | inr b =>
        simp only [edgeDelta]
        by_cases hj : j = b
        · subst hj; simp
        · simp [hj, Ne.symm hj]
    | inr b =>
      cases v with
      | inl a =>
        simp only [edgeDelta]
        by_cases hj : j = b
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      | inr _ => simp [adj] at h
  have hrow_path : ∀ l s i, l.IsChain adj → 2 ≤ l.length →
      (∑ j : Fin n, pathDelta s l i j) =
      (if l.head? = some (Sum.inl i) then s else 0) +
      (if l.getLast? = some (Sum.inl i) then -((-1 : ℝ) ^ (l.length - 1)) * s else 0) := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons u rest ih =>
      cases rest with
      | nil => intro _ _ _ h; simp at h
      | cons v tail =>
        intro s i hch _
        have hch' := List.isChain_cons.mp hch
        have hch1 : adj u v := hch'.1 v (by simp)
        simp_rw [hpd_cons]
        rw [Finset.sum_add_distrib, hedge_row u v s i hch1]
        cases tail with
        | nil =>
          simp_rw [hpd_one]
          simp only [Finset.sum_const_zero, add_zero, List.head?_cons,
            List.getLast?_cons_cons, List.getLast?_singleton, List.length_cons, List.length_nil,
            Option.some.injEq]
          norm_num
        | cons w rest2 =>
          rw [ih (-s) i hch'.2 (by simp)]
          simp only [List.head?_cons, List.getLast?_cons_cons, List.length_cons, Nat.add_sub_cancel,
            Option.some.injEq]
          have hpow : -((-1 : ℝ) ^ (rest2.length + 1 + 1)) * s =
              -((-1 : ℝ) ^ (rest2.length + 1)) * (-s) := by
            rw [pow_succ]; ring
          rw [hpow]
          by_cases hv : v = Sum.inl i <;> simp [hv] <;> ring
  have hcol_path : ∀ l s j, l.IsChain adj → 2 ≤ l.length →
      (∑ i : Fin m, pathDelta s l i j) =
      (if l.head? = some (Sum.inr j) then s else 0) +
      (if l.getLast? = some (Sum.inr j) then -((-1 : ℝ) ^ (l.length - 1)) * s else 0) := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons u rest ih =>
      cases rest with
      | nil => intro _ _ _ h; simp at h
      | cons v tail =>
        intro s j hch _
        have hch' := List.isChain_cons.mp hch
        have hch1 : adj u v := hch'.1 v (by simp)
        simp_rw [hpd_cons]
        rw [Finset.sum_add_distrib, hedge_col u v s j hch1]
        cases tail with
        | nil =>
          simp_rw [hpd_one]
          simp only [Finset.sum_const_zero, add_zero, List.head?_cons,
            List.getLast?_cons_cons, List.getLast?_singleton, List.length_cons, List.length_nil,
            Option.some.injEq]
          norm_num
        | cons w rest2 =>
          rw [ih (-s) j hch'.2 (by simp)]
          simp only [List.head?_cons, List.getLast?_cons_cons, List.length_cons, Nat.add_sub_cancel,
            Option.some.injEq]
          have hpow : -((-1 : ℝ) ^ (rest2.length + 1 + 1)) * s =
              -((-1 : ℝ) ^ (rest2.length + 1)) * (-s) := by
            rw [pow_succ]; ring
          rw [hpow]
          by_cases hv : v = Sum.inr j <;> simp [hv] <;> ring
  have hchain_parity : ∀ l : List (Fin m ⊕ Fin n),
      l.IsChain adj →
      ∀ u v, l.head? = some u → l.getLast? = some v →
      ((u.isLeft ↔ v.isLeft) ↔ Odd l.length) := by
    intro l
    induction l with
    | nil =>
      intro _ _ _ hu _
      cases hu
    | cons a rest ih =>
      cases rest with
      | nil =>
        intro _ u v hu hv
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton,
          List.length_singleton] at hu hv ⊢
        subst hu; subst hv
        exact ⟨fun _ => ⟨0, rfl⟩, fun _ => Iff.rfl⟩
      | cons b tail =>
        intro hch u v hu hv
        have hch' := List.isChain_cons.mp hch
        have hch1 : adj a b := hch'.1 b (by simp)
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons] at hu hv
        subst hu
        have hih := ih hch'.2 b v (by simp) hv
        have ha_lr : a.isLeft ↔ ¬ b.isLeft := by cases a <;> cases b <;> simp [adj] at hch1 ⊢
        simp only [List.length_cons]
        constructor
        · intro h
          have hnbv : ¬ (b.isLeft ↔ v.isLeft) := by tauto
          have hnot_odd : ¬ Odd (tail.length + 1) := mt hih.mpr hnbv
          rcases Nat.even_or_odd (tail.length + 1) with ⟨k, hk⟩ | ho
          · exact ⟨k, by omega⟩
          · exact absurd ho hnot_odd
        · intro ⟨k, hk⟩
          have hnot_odd : ¬ Odd (tail.length + 1) := by rintro ⟨r, hr⟩; omega
          have hnbv : ¬ (b.isLeft ↔ v.isLeft) := mt hih.mp hnot_odd
          tauto
  have hedge_zero_of_not_mem : ∀ l s u v a b,
      (u = Sum.inl a ∧ v = Sum.inr b ∨ u = Sum.inr b ∧ v = Sum.inl a) →
      (u ∉ l ∨ v ∉ l) →
      pathDelta s l a b = 0 := by
    intro l
    induction l with
    | nil => intro s _ _ a b _ _; exact hpd_nil s a b
    | cons x rest ih =>
      cases rest with
      | nil => intro s _ _ a b _ _; exact hpd_one s x a b
      | cons y tail =>
        intro s u v a b huv hnot
        rw [hpd_cons]
        have h1 : edgeDelta x y s a b = 0 := by
          cases x <;> cases y <;> simp only [edgeDelta]
          · split_ifs with h
            · rcases h with ⟨rfl, rfl⟩
              rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hnot with h | h <;> exact absurd (by simp) h
              · rcases hnot with h | h <;> exact absurd (by simp) h
            · rfl
          · split_ifs with h
            · rcases h with ⟨rfl, rfl⟩
              rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hnot with h | h <;> exact absurd (by simp) h
              · rcases hnot with h | h <;> exact absurd (by simp) h
            · rfl
        have hnot' : u ∉ y :: tail ∨ v ∉ y :: tail := by
          rcases hnot with h | h
          · left; intro hm; exact h (List.mem_cons_of_mem x hm)
          · right; intro hm; exact h (List.mem_cons_of_mem x hm)
        rw [h1, ih (-s) u v a b huv hnot', add_zero]
  have hdelta_of_good : ∀ (δ : Fin m → Fin n → ℝ),
      (∃ a b, δ a b ≠ 0) →
      (∀ a b, (a, b) ∉ F x → δ a b = 0) →
      (∀ i, ∑ j, δ i j = 0) →
      (∀ j, (∑ i, δ i j) ≠ 0 → ∃ i₀, (i₀, j) ∈ F x ∧ ∀ i', i' ≠ i₀ → (i', j) ∉ F x) →
      (Finset.univ.filter fun j => (∑ i, δ i j) ≠ 0).card ≤ 2 →
      ∃ y z t, ok y ∧ ok z ∧ (0:ℝ) < t ∧ t < 1 ∧
        (∀ i j, x i j = t*y i j + (1-t)*z i j) ∧
        (F y).card < (F x).card ∧ (F z).card < (F x).card ∧
        (Finset.univ.filter fun j => C y j ≠ C z j).card ≤ 2 := by
    intro δ hne hsup hrow hleaf hcols
    let D : Finset (Fin m × Fin n) := (F x).filter (fun p => δ p.1 p.2 ≠ 0)
    have hDne : D.Nonempty := by
      obtain ⟨a, b, hab⟩ := hne
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨?_, hab⟩⟩
      by_contra hnot
      exact hab (hsup a b hnot)
    let capPos : Fin m × Fin n → ℝ := fun p =>
      if 0 < δ p.1 p.2 then (1 - x p.1 p.2) / δ p.1 p.2 else -x p.1 p.2 / δ p.1 p.2
    let capNeg : Fin m × Fin n → ℝ := fun p =>
      if 0 < δ p.1 p.2 then x p.1 p.2 / δ p.1 p.2 else (x p.1 p.2 - 1) / δ p.1 p.2
    have hcp_pos : ∀ p ∈ D, 0 < capPos p := by
      intro p hp
      simp only [D, F, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only [capPos]
      split_ifs with hpos
      · exact div_pos (by linarith) hpos
      · have hneg : δ p.1 p.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp.2
        exact div_pos_of_neg_of_neg (by linarith) hneg
    have hcn_pos : ∀ p ∈ D, 0 < capNeg p := by
      intro p hp
      simp only [D, F, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only [capNeg]
      split_ifs with hpos
      · exact div_pos hp.1.1 hpos
      · have hneg : δ p.1 p.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp.2
        exact div_pos_of_neg_of_neg (by linarith) hneg
    let εp : ℝ := (D.image capPos).min' (hDne.image capPos)
    let εn : ℝ := (D.image capNeg).min' (hDne.image capNeg)
    have hεp_pos : 0 < εp := by
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hDne.image capPos))
      dsimp only [εp]; rw [← hpeq]; exact hcp_pos p hp
    have hεn_pos : 0 < εn := by
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hDne.image capNeg))
      dsimp only [εn]; rw [← hpeq]; exact hcn_pos p hp
    have hεp_le : ∀ p ∈ D, εp ≤ capPos p := fun p hp =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem capPos hp)
    have hεn_le : ∀ p ∈ D, εn ≤ capNeg p := fun p hp =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem capNeg hp)
    let y : Fin m → Fin n → ℝ := fun i j => x i j + εp * δ i j
    let z : Fin m → Fin n → ℝ := fun i j => x i j - εn * δ i j
    let t : ℝ := εn / (εp + εn)
    have hy_bd : ∀ i j, 0 ≤ y i j ∧ y i j ≤ 1 := by
      intro i j
      dsimp only [y]
      by_cases h0 : δ i j = 0
      · rw [h0, mul_zero, add_zero]; exact ⟨hx_nn i j, hx_le1 i j⟩
      · have hpD : (i, j) ∈ D := Finset.mem_filter.mpr ⟨by by_contra hnot; exact h0 (hsup i j hnot), h0⟩
        have hle := hεp_le (i, j) hpD
        dsimp only [capPos] at hle
        split_ifs at hle with hpos
        · have hmul : εp * δ i j ≤ 1 - x i j := (le_div_iff₀ hpos).mp hle
          exact ⟨by linarith [hx_nn i j, mul_pos hεp_pos hpos], by linarith⟩
        · have hneg : δ i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          have hmul : -x i j ≤ εp * δ i j := (le_div_iff_of_neg hneg).mp hle
          exact ⟨by linarith, by linarith [hx_le1 i j, mul_neg_of_pos_of_neg hεp_pos hneg]⟩
    have hz_bd : ∀ i j, 0 ≤ z i j ∧ z i j ≤ 1 := by
      intro i j
      dsimp only [z]
      by_cases h0 : δ i j = 0
      · rw [h0, mul_zero, sub_zero]; exact ⟨hx_nn i j, hx_le1 i j⟩
      · have hpD : (i, j) ∈ D := Finset.mem_filter.mpr ⟨by by_contra hnot; exact h0 (hsup i j hnot), h0⟩
        have hle := hεn_le (i, j) hpD
        dsimp only [capNeg] at hle
        split_ifs at hle with hpos
        · have hmul : εn * δ i j ≤ x i j := (le_div_iff₀ hpos).mp hle
          exact ⟨by linarith, by linarith [hx_le1 i j, mul_pos hεn_pos hpos]⟩
        · have hneg : δ i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          have hmul : x i j - 1 ≤ εn * δ i j := (le_div_iff_of_neg hneg).mp hle
          exact ⟨by linarith [hx_nn i j, mul_neg_of_pos_of_neg hεn_pos hneg], by linarith⟩
    have hok_y : ok y := by
      refine ⟨fun i j => (hy_bd i j).1, ?_, ?_⟩
      · intro i
        dsimp only [y]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrow i, mul_zero, add_zero, hx_row i]
      · intro j
        dsimp only [C, y]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        by_cases hc0 : ∑ i : Fin m, δ i j = 0
        · rw [hc0, mul_zero, add_zero]; exact hx_col j
        · obtain ⟨i₀, hi₀, hl⟩ := hleaf j hc0
          have hx0 : ∀ i', i' ≠ i₀ → x i' j = 0 := hcol_leaf_zero j i₀ hi₀ hl
          have hd0 : ∀ i', i' ≠ i₀ → δ i' j = 0 := fun i' hne => hsup i' j (hl i' hne)
          have hsum_eq : (∑ i : Fin m, x i j) + εp * (∑ i : Fin m, δ i j) = y i₀ j := by
            rw [Finset.sum_eq_single i₀ (fun i' _ hne => hx0 i' hne) (by simp),
                Finset.sum_eq_single i₀ (fun i' _ hne => hd0 i' hne) (by simp)]
          rw [hsum_eq]
          exact (hy_bd i₀ j).2
    have hok_z : ok z := by
      refine ⟨fun i j => (hz_bd i j).1, ?_, ?_⟩
      · intro i
        dsimp only [z]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, mul_zero, sub_zero, hx_row i]
      · intro j
        dsimp only [C, z]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        by_cases hc0 : ∑ i : Fin m, δ i j = 0
        · rw [hc0, mul_zero, sub_zero]; exact hx_col j
        · obtain ⟨i₀, hi₀, hl⟩ := hleaf j hc0
          have hx0 : ∀ i', i' ≠ i₀ → x i' j = 0 := hcol_leaf_zero j i₀ hi₀ hl
          have hd0 : ∀ i', i' ≠ i₀ → δ i' j = 0 := fun i' hne => hsup i' j (hl i' hne)
          have hsum_eq : (∑ i : Fin m, x i j) - εn * (∑ i : Fin m, δ i j) = z i₀ j := by
            rw [Finset.sum_eq_single i₀ (fun i' _ hne => hx0 i' hne) (by simp),
                Finset.sum_eq_single i₀ (fun i' _ hne => hd0 i' hne) (by simp)]
          rw [hsum_eq]
          exact (hz_bd i₀ j).2
    have hFy_sub : F y ⊆ F x := by
      intro p hp
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hnot
      have h0 : δ p.1 p.2 = 0 :=
        hsup p.1 p.2 (by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot)
      dsimp only [y] at hp
      rw [h0, mul_zero, add_zero] at hp
      exact hnot hp
    have hFz_sub : F z ⊆ F x := by
      intro p hp
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hnot
      have h0 : δ p.1 p.2 = 0 :=
        hsup p.1 p.2 (by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot)
      dsimp only [z] at hp
      rw [h0, mul_zero, sub_zero] at hp
      exact hnot hp
    have hFy_lt : (F y).card < (F x).card := by
      obtain ⟨p, hpD, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hDne.image capPos))
      have hpFx : p ∈ F x := (Finset.mem_filter.mp hpD).1
      have hpne : δ p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hpD).2
      have hnot_y : p ∉ F y := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [y]
        have hε : εp = capPos p := hpeq.symm
        dsimp only [capPos] at hε
        split_ifs at hε with hpos
        · rw [hε, div_mul_cancel₀ _ (ne_of_gt hpos)]
          intro ⟨_, hlt⟩; linarith
        · rw [hε, div_mul_cancel₀ _ hpne]
          intro ⟨hgt, _⟩; linarith
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hFy_sub, fun heq => hnot_y (heq ▸ hpFx)⟩)
    have hFz_lt : (F z).card < (F x).card := by
      obtain ⟨p, hpD, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hDne.image capNeg))
      have hpFx : p ∈ F x := (Finset.mem_filter.mp hpD).1
      have hpne : δ p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hpD).2
      have hnot_z : p ∉ F z := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [z]
        have hε : εn = capNeg p := hpeq.symm
        dsimp only [capNeg] at hε
        split_ifs at hε with hpos
        · rw [hε, div_mul_cancel₀ _ (ne_of_gt hpos)]
          intro ⟨hgt, _⟩; linarith
        · rw [hε, div_mul_cancel₀ _ hpne]
          intro ⟨_, hlt⟩; linarith
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hFz_sub, fun heq => hnot_z (heq ▸ hpFx)⟩)
    have hC_sub : (Finset.univ.filter fun j => C y j ≠ C z j) ⊆
        (Finset.univ.filter fun j => (∑ i, δ i j) ≠ 0) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro h0
      apply hj
      dsimp only [C, y, z]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0]
      ring
    refine ⟨y, z, t, hok_y, hok_z, div_pos hεn_pos (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith), ?_, hFy_lt, hFz_lt,
      le_trans (Finset.card_le_card hC_sub) hcols⟩
    intro i j
    dsimp only [t, y, z]
    have hne_sum : εp + εn ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne_sum]
    ring
  have hcycle_delta : ∀ (c : List (Fin m ⊕ Fin n)),
      c.Nodup → c.IsChain adj → 4 ≤ c.length →
      ∀ u v, c.head? = some u → c.getLast? = some v → adj v u →
      ∃ δ : Fin m → Fin n → ℝ,
        (∃ a b, δ a b ≠ 0) ∧
        (∀ a b, (a, b) ∉ F x → δ a b = 0) ∧
        (∀ i, ∑ j, δ i j = 0) ∧
        (∀ j, ∑ i, δ i j = 0) := by
    intro c hnd hch hlen u v hu hv hvu
    let c' : List (Fin m ⊕ Fin n) := c ++ [u]
    have hc'_ch : c'.IsChain adj := by
      refine List.isChain_append.mpr ⟨hch, by simp, ?_⟩
      intro x hx y hy
      rw [hv] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_singleton] at hx hy
      subst hx; subst hy
      exact hvu
    have hc'_head : c'.head? = some u := by
      cases c with
      | nil => simp at hu
      | cons a rest => simp only [c', List.cons_append, List.head?_cons] at hu ⊢; exact hu
    have hc'_last : c'.getLast? = some u := by simp [c']
    have hc'_len : c'.length = c.length + 1 := by simp [c']
    have hc_even : Even c.length := by
      have hbip := hadj_bip v u hvu
      have hvu_l : v.isLeft ↔ ¬ u.isLeft := by cases v <;> cases u <;> simp [adj] at hvu ⊢
      have hnot_odd : ¬ Odd c.length := by
        intro ho
        have := (hchain_parity c hch u v hu hv).mpr ho
        tauto
      exact Nat.not_odd_iff_even.mp hnot_odd
    have hpow : -((-1 : ℝ) ^ (c'.length - 1)) * (1 : ℝ) = -1 := by
      rw [hc'_len, Nat.add_sub_cancel]
      rcases hc_even with ⟨k, hk⟩
      rw [hk, show k + k = 2 * k by omega, pow_mul]
      norm_num
    refine ⟨pathDelta 1 c', ?_, ?_, ?_, ?_⟩
    · cases c with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlen
        | cons b tail =>
          cases tail with
          | nil => simp at hlen
          | cons w rest2 =>
            simp only [List.head?_cons, Option.some.injEq] at hu
            subst a
            have hch1 : adj u b := (List.isChain_cons.mp hch).1 b (by simp)
            have hnd1 := List.nodup_cons.mp hnd
            have hnd2 := List.nodup_cons.mp hnd1.2
            have hb_not_tail : b ∉ w :: rest2 ++ [u] := by
              intro hm
              rcases List.mem_append.mp hm with hm1 | hm2
              · exact hnd2.1 hm1
              · simp only [List.mem_singleton] at hm2
                exact hnd1.1 (by rw [← hm2]; simp)
            have hw_ne_u : w ≠ u := fun heq => hnd1.1 (by rw [← heq]; simp)
            cases u with
            | inl a0 =>
              cases b with
              | inl _ => simp [adj] at hch1
              | inr b0 =>
                refine ⟨a0, b0, ?_⟩
                have hval : pathDelta 1 c' a0 b0 = 1 := by
                  show pathDelta 1 (Sum.inl a0 :: Sum.inr b0 :: w :: (rest2 ++ [Sum.inl a0])) a0 b0 = 1
                  rw [hpd_cons 1 (Sum.inl a0) (Sum.inr b0) (w :: (rest2 ++ [Sum.inl a0])) a0 b0,
                      hpd_cons (-1) (Sum.inr b0) w (rest2 ++ [Sum.inl a0]) a0 b0]
                  have he1 : edgeDelta (Sum.inl a0) (Sum.inr b0) 1 a0 b0 = 1 := by simp [edgeDelta]
                  have he2 : edgeDelta (Sum.inr b0) w (-1) a0 b0 = 0 := by
                    cases w with
                    | inl a1 =>
                      simp only [edgeDelta]
                      split_ifs with h
                      · rcases h with ⟨rfl, _⟩; exact absurd rfl hw_ne_u
                      · rfl
                    | inr _ => rfl
                  have hr0 : pathDelta (-(-1)) (w :: (rest2 ++ [Sum.inl a0])) a0 b0 = 0 :=
                    hedge_zero_of_not_mem _ _ (Sum.inl a0) (Sum.inr b0) a0 b0 (Or.inl ⟨rfl, rfl⟩)
                      (Or.inr hb_not_tail)
                  rw [he1, he2, hr0]; ring
                rw [hval]; norm_num
            | inr b0 =>
              cases b with
              | inr _ => simp [adj] at hch1
              | inl a0 =>
                refine ⟨a0, b0, ?_⟩
                have hval : pathDelta 1 c' a0 b0 = 1 := by
                  show pathDelta 1 (Sum.inr b0 :: Sum.inl a0 :: w :: (rest2 ++ [Sum.inr b0])) a0 b0 = 1
                  rw [hpd_cons 1 (Sum.inr b0) (Sum.inl a0) (w :: (rest2 ++ [Sum.inr b0])) a0 b0,
                      hpd_cons (-1) (Sum.inl a0) w (rest2 ++ [Sum.inr b0]) a0 b0]
                  have he1 : edgeDelta (Sum.inr b0) (Sum.inl a0) 1 a0 b0 = 1 := by simp [edgeDelta]
                  have he2 : edgeDelta (Sum.inl a0) w (-1) a0 b0 = 0 := by
                    cases w with
                    | inr b1 =>
                      simp only [edgeDelta]
                      split_ifs with h
                      · rcases h with ⟨_, rfl⟩; exact absurd rfl hw_ne_u
                      · rfl
                    | inl _ => rfl
                  have hr0 : pathDelta (-(-1)) (w :: (rest2 ++ [Sum.inr b0])) a0 b0 = 0 :=
                    hedge_zero_of_not_mem _ _ (Sum.inl a0) (Sum.inr b0) a0 b0 (Or.inl ⟨rfl, rfl⟩)
                      (Or.inl hb_not_tail)
                  rw [he1, he2, hr0]; ring
                rw [hval]; norm_num
    · intro a b hnot
      exact hsupp c' 1 a b hnot hc'_ch
    · intro i
      rw [hrow_path c' 1 i hc'_ch (by omega), hc'_head, hc'_last, hpow]
      split_ifs <;> ring
    · intro j
      rw [hcol_path c' 1 j hc'_ch (by omega), hc'_head, hc'_last, hpow]
      split_ifs <;> ring
  have hhas_cycle : ∀ (u w : Fin m ⊕ Fin n) (rest : List (Fin m ⊕ Fin n)) (v : Fin m ⊕ Fin n),
      (u :: w :: rest).Nodup → (u :: w :: rest).IsChain adj →
      v ∈ rest → adj v u →
      ∃ c : List (Fin m ⊕ Fin n),
        c.Nodup ∧ c.IsChain adj ∧ 4 ≤ c.length ∧
        ∃ a b, c.head? = some a ∧ c.getLast? = some b ∧ adj b a := by
    intro u w rest v hnd hch hmem hvu
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hmem
    let c : List (Fin m ⊕ Fin n) := u :: w :: (p ++ [v])
    have heq_l : u :: w :: rest = c ++ q := by
      rw [hpq]; simp [c, List.append_assoc]
    have hc_nd : c.Nodup := (List.nodup_append.mp (heq_l ▸ hnd)).1
    have hc_ch : c.IsChain adj := (List.isChain_append.mp (heq_l ▸ hch)).1
    have hc_head : c.head? = some u := rfl
    have hc_last : c.getLast? = some v := by
      dsimp only [c]
      rw [← List.cons_append, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    have hc_len3 : 3 ≤ c.length := by simp [c]
    have hc_even : Even c.length := by
      have hvu_l : v.isLeft ↔ ¬ u.isLeft := by cases v <;> cases u <;> simp [adj] at hvu ⊢
      have hnot_odd : ¬ Odd c.length := by
        intro ho
        have := (hchain_parity c hc_ch u v hc_head hc_last).mpr ho
        tauto
      exact Nat.not_odd_iff_even.mp hnot_odd
    have hc_len4 : 4 ≤ c.length := by rcases hc_even with ⟨k, hk⟩; omega
    exact ⟨c, hc_nd, hc_ch, hc_len4, u, v, hc_head, hc_last, hvu⟩
  have hextend : ∀ (k : ℕ) (l : List (Fin m ⊕ Fin n)),
      m + n - l.length ≤ k →
      l.Nodup → l.IsChain adj → 2 ≤ l.length →
      (∃ c : List (Fin m ⊕ Fin n),
        c.Nodup ∧ c.IsChain adj ∧ 4 ≤ c.length ∧
        ∃ a b, c.head? = some a ∧ c.getLast? = some b ∧ adj b a) ∨
      (∃ l' : List (Fin m ⊕ Fin n),
        l'.Nodup ∧ l'.IsChain adj ∧ 2 ≤ l'.length ∧
        l'.getLast? = l.getLast? ∧
        ∃ j : Fin n, l'.head? = some (Sum.inr j) ∧
          ∃ i₀, (i₀, j) ∈ F x ∧ ∀ i', i' ≠ i₀ → (i', j) ∉ F x) := by
    intro k
    induction k with
    | zero =>
      intro l hk hnd hch hlen
      cases l with
      | nil => simp at hlen
      | cons u rest =>
        cases rest with
        | nil => simp at hlen
        | cons w tail =>
          have hfull : (u :: w :: tail).length = Fintype.card (Fin m ⊕ Fin n) := by
            have hle : (u :: w :: tail).length ≤ Fintype.card (Fin m ⊕ Fin n) :=
              hnd.length_le_card
            simp only [Fintype.card_sum, Fintype.card_fin] at hle ⊢
            omega
          have hto_univ : (u :: w :: tail).toFinset = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd]; exact hfull)
          have hmem_all : ∀ v : Fin m ⊕ Fin n, v ∈ u :: w :: tail := fun v =>
            List.mem_toFinset.mp (hto_univ ▸ Finset.mem_univ v)
          have hch1 : adj u w := (List.isChain_cons.mp hch).1 w (by simp)
          cases u with
          | inl i =>
            cases w with
            | inl _ => simp [adj] at hch1
            | inr j =>
              obtain ⟨j', hj'ne, hj'F⟩ := hrow_deg i j hch1
              have hmem_j' : Sum.inr j' ∈ tail := by
                rcases List.mem_cons.mp (hmem_all (Sum.inr j')) with h1 | h2
                · cases h1
                · rcases List.mem_cons.mp h2 with h3 | h4
                  · exact absurd (Sum.inr.inj h3) hj'ne
                  · exact h4
              exact Or.inl (hhas_cycle (Sum.inl i) (Sum.inr j) tail (Sum.inr j') hnd hch hmem_j' hj'F)
          | inr j =>
            cases w with
            | inr _ => simp [adj] at hch1
            | inl i =>
              by_cases hother : ∃ i' : Fin m, i' ≠ i ∧ (i', j) ∈ F x
              · obtain ⟨i', hi'ne, hi'F⟩ := hother
                have hmem_i' : Sum.inl i' ∈ tail := by
                  rcases List.mem_cons.mp (hmem_all (Sum.inl i')) with h1 | h2
                  · cases h1
                  · rcases List.mem_cons.mp h2 with h3 | h4
                    · exact absurd (Sum.inl.inj h3) hi'ne
                    · exact h4
                exact Or.inl (hhas_cycle (Sum.inr j) (Sum.inl i) tail (Sum.inl i') hnd hch hmem_i' hi'F)
              · push Not at hother
                exact Or.inr ⟨Sum.inr j :: Sum.inl i :: tail, hnd, hch, hlen, rfl, j, rfl, i, hch1, hother⟩
    | succ k ih =>
      intro l hk hnd hch hlen
      cases l with
      | nil => simp at hlen
      | cons u rest =>
        cases rest with
        | nil => simp at hlen
        | cons w tail =>
          have hch1 : adj u w := (List.isChain_cons.mp hch).1 w (by simp)
          cases u with
          | inl i =>
            cases w with
            | inl _ => simp [adj] at hch1
            | inr j =>
              obtain ⟨j', hj'ne, hj'F⟩ := hrow_deg i j hch1
              by_cases hmem : Sum.inr j' ∈ Sum.inl i :: Sum.inr j :: tail
              · have hmem_j' : Sum.inr j' ∈ tail := by
                  rcases List.mem_cons.mp hmem with h1 | h2
                  · cases h1
                  · rcases List.mem_cons.mp h2 with h3 | h4
                    · exact absurd (Sum.inr.inj h3) hj'ne
                    · exact h4
                exact Or.inl (hhas_cycle (Sum.inl i) (Sum.inr j) tail (Sum.inr j') hnd hch hmem_j' hj'F)
              · have hnd' : (Sum.inr j' :: Sum.inl i :: Sum.inr j :: tail).Nodup :=
                  List.nodup_cons.mpr ⟨hmem, hnd⟩
                have hch' : (Sum.inr j' :: Sum.inl i :: Sum.inr j :: tail).IsChain adj :=
                  List.isChain_cons.mpr ⟨by simp [adj, hj'F], hch⟩
                have hlen_le : (Sum.inr j' :: Sum.inl i :: Sum.inr j :: tail).length ≤ m + n := by
                  have := hnd'.length_le_card
                  simpa [Fintype.card_sum, Fintype.card_fin] using this
                have hk' : m + n - (Sum.inr j' :: Sum.inl i :: Sum.inr j :: tail).length ≤ k := by
                  simp only [List.length_cons] at hk hlen_le ⊢; omega
                have hres := ih (Sum.inr j' :: Sum.inl i :: Sum.inr j :: tail) hk' hnd' hch' (by simp)
                simpa [List.getLast?_cons_cons] using hres
          | inr j =>
            cases w with
            | inr _ => simp [adj] at hch1
            | inl i =>
              by_cases hother : ∃ i' : Fin m, i' ≠ i ∧ (i', j) ∈ F x
              · obtain ⟨i', hi'ne, hi'F⟩ := hother
                by_cases hmem : Sum.inl i' ∈ Sum.inr j :: Sum.inl i :: tail
                · have hmem_i' : Sum.inl i' ∈ tail := by
                    rcases List.mem_cons.mp hmem with h1 | h2
                    · cases h1
                    · rcases List.mem_cons.mp h2 with h3 | h4
                      · exact absurd (Sum.inl.inj h3) hi'ne
                      · exact h4
                  exact Or.inl (hhas_cycle (Sum.inr j) (Sum.inl i) tail (Sum.inl i') hnd hch hmem_i' hi'F)
                · have hnd' : (Sum.inl i' :: Sum.inr j :: Sum.inl i :: tail).Nodup :=
                    List.nodup_cons.mpr ⟨hmem, hnd⟩
                  have hch' : (Sum.inl i' :: Sum.inr j :: Sum.inl i :: tail).IsChain adj :=
                    List.isChain_cons.mpr ⟨by simp [adj, hi'F], hch⟩
                  have hlen_le : (Sum.inl i' :: Sum.inr j :: Sum.inl i :: tail).length ≤ m + n := by
                    have := hnd'.length_le_card
                    simpa [Fintype.card_sum, Fintype.card_fin] using this
                  have hk' : m + n - (Sum.inl i' :: Sum.inr j :: Sum.inl i :: tail).length ≤ k := by
                    simp only [List.length_cons] at hk hlen_le ⊢; omega
                  have hres := ih (Sum.inl i' :: Sum.inr j :: Sum.inl i :: tail) hk' hnd' hch' (by simp)
                  simpa [List.getLast?_cons_cons] using hres
              · push Not at hother
                exact Or.inr ⟨Sum.inr j :: Sum.inl i :: tail, hnd, hch, hlen, rfl, j, rfl, i, hch1, hother⟩
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hFne
  have hl0_nd : ([Sum.inl i₀, Sum.inr j₀] : List (Fin m ⊕ Fin n)).Nodup := by simp
  have hl0_ch : ([Sum.inl i₀, Sum.inr j₀] : List (Fin m ⊕ Fin n)).IsChain adj := by simp [adj, hij₀]
  rcases hextend (m + n) [Sum.inl i₀, Sum.inr j₀] (by omega) hl0_nd hl0_ch (by simp) with
    ⟨c, hc_nd, hc_ch, hc_len, u, v, hu, hv, hvu⟩ |
    ⟨l₁, hl1_nd, hl1_ch, hl1_len, _, j₁, hj1_head, hj1_leaf⟩
  · obtain ⟨δ, hne, hsup, hrow, hcol⟩ := hcycle_delta c hc_nd hc_ch hc_len u v hu hv hvu
    exact hdelta_of_good δ hne hsup hrow (fun j hj => absurd (hcol j) hj)
      (by simp only [hcol, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.zero_le])
  · have hl1r_nd : l₁.reverse.Nodup := List.nodup_reverse.mpr hl1_nd
    have hl1r_ch : l₁.reverse.IsChain adj := by
      rw [List.isChain_reverse]
      exact hl1_ch.imp (fun a b h => hadj_symm a b h)
    have hl1r_len : 2 ≤ l₁.reverse.length := by simp [hl1_len]
    have hl1r_last : l₁.reverse.getLast? = some (Sum.inr j₁) := by
      rw [List.getLast?_reverse]; exact hj1_head
    rcases hextend (m + n) l₁.reverse (by omega) hl1r_nd hl1r_ch hl1r_len with
      ⟨c, hc_nd, hc_ch, hc_len, u, v, hu, hv, hvu⟩ |
      ⟨l₂, hl2_nd, hl2_ch, hl2_len, hl2_last_eq, j₂, hj2_head, hj2_leaf⟩
    · obtain ⟨δ, hne, hsup, hrow, hcol⟩ := hcycle_delta c hc_nd hc_ch hc_len u v hu hv hvu
      exact hdelta_of_good δ hne hsup hrow (fun j hj => absurd (hcol j) hj)
        (by simp only [hcol, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.zero_le])
    · have hl2_last : l₂.getLast? = some (Sum.inr j₁) := hl2_last_eq.trans hl1r_last
      have hne_delta : ∃ a b, pathDelta 1 l₂ a b ≠ 0 := by
        cases l₂ with
        | nil => simp at hl2_len
        | cons u rest =>
          cases rest with
          | nil => simp at hl2_len
          | cons v tail =>
            simp only [List.head?_cons, Option.some.injEq] at hj2_head
            subst hj2_head
            have hch1 : adj (Sum.inr j₂) v := (List.isChain_cons.mp hl2_ch).1 v (by simp)
            have hnd1 := List.nodup_cons.mp hl2_nd
            cases v with
            | inr _ => simp [adj] at hch1
            | inl a0 =>
              refine ⟨a0, j₂, ?_⟩
              rw [hpd_cons 1 (Sum.inr j₂) (Sum.inl a0) tail a0 j₂]
              have he1 : edgeDelta (Sum.inr j₂) (Sum.inl a0) 1 a0 j₂ = 1 := by simp [edgeDelta]
              have hr0 : pathDelta (-1) (Sum.inl a0 :: tail) a0 j₂ = 0 :=
                hedge_zero_of_not_mem _ _ (Sum.inl a0) (Sum.inr j₂) a0 j₂ (Or.inl ⟨rfl, rfl⟩)
                  (Or.inr hnd1.1)
              rw [he1, hr0, add_zero]; norm_num
      have hsup_delta : ∀ a b, (a, b) ∉ F x → pathDelta 1 l₂ a b = 0 :=
        fun a b hnot => hsupp l₂ 1 a b hnot hl2_ch
      have hrow_delta : ∀ i, ∑ j, pathDelta 1 l₂ i j = 0 := by
        intro i
        rw [hrow_path l₂ 1 i hl2_ch hl2_len, hj2_head, hl2_last]
        simp
      have hcol_leaf_delta : ∀ j, (∑ i, pathDelta 1 l₂ i j) ≠ 0 →
          ∃ i₀, (i₀, j) ∈ F x ∧ ∀ i', i' ≠ i₀ → (i', j) ∉ F x := by
        intro j hj
        rw [hcol_path l₂ 1 j hl2_ch hl2_len, hj2_head, hl2_last] at hj
        by_cases h1 : j = j₂
        · subst h1; exact hj2_leaf
        · by_cases h2 : j = j₁
          · subst h2; exact hj1_leaf
          · exfalso; simp [Ne.symm h1, Ne.symm h2] at hj
      have hcols_card : (Finset.univ.filter fun j => (∑ i, pathDelta 1 l₂ i j) ≠ 0).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun j => (∑ i, pathDelta 1 l₂ i j) ≠ 0) ⊆ {j₁, j₂} := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hj ⊢
          rw [hcol_path l₂ 1 j hl2_ch hl2_len, hj2_head, hl2_last] at hj
          by_contra hnot
          push Not at hnot
          simp [Ne.symm hnot.1, Ne.symm hnot.2] at hj
        calc (Finset.univ.filter fun j => (∑ i, pathDelta 1 l₂ i j) ≠ 0).card
            ≤ ({j₁, j₂} : Finset (Fin n)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      exact hdelta_of_good (pathDelta 1 l₂) hne_delta hsup_delta hrow_delta hcol_leaf_delta hcols_card
