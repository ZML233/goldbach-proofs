import Mathlib

private lemma tree_cost_inter_sep_eq {n : ℕ} {W : ℕ → Finset ℕ} {p : ℕ → ℕ}
    (hk_lt : p n < n)
    (hsep : W n ∩ ((Finset.range n).biUnion W) ⊆ W (p n)) :
    W n ∩ ((Finset.range n).biUnion W) = W n ∩ W (p n) := by
  classical
  ext x
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨hWn, i, hi, hWi⟩
    refine ⟨hWn, hsep ?_⟩
    exact Finset.mem_inter.mpr ⟨hWn, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hWi⟩⟩
  · rintro ⟨hWn, hWp⟩
    exact ⟨hWn, p n, hk_lt, hWp⟩

private lemma tree_cost_telescope {n : ℕ} {W : ℕ → Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ i ∈ Finset.Ico 1 n, p i < i)
    (w : ℕ → Finset ℕ → ℤ) (X : Finset ℕ) :
    ∑ i ∈ Finset.range n,
      (if i = 0 then (0 : ℤ) else w i ((X ∩ W i) ∩ (W i ∩ W (p i)))) =
    ∑ i ∈ Finset.range n,
      ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i),
        w j ((X ∩ W i) ∩ (W j ∩ W (p j))) := by
  classical
  have h1 :
      ∑ i ∈ Finset.range n,
        (if i = 0 then (0 : ℤ) else w i ((X ∩ W i) ∩ (W i ∩ W (p i)))) =
      ∑ j ∈ Finset.Ico 1 n, w j (X ∩ (W j ∩ W (p j))) := by
    have hsub : Finset.Ico 1 n ⊆ Finset.range n := by
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl ?_
      intro j hj
      have hj0 : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hj).1
      rw [ite_eq_right hj0]
      congr 1
      ext x
      simp only [Finset.mem_inter]
      tauto
    · intro i hi hni
      have hi0 : i = 0 := by
        have hlt : i < n := Finset.mem_range.mp hi
        by_contra hne
        exact hni (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne, hlt⟩)
      rw [ite_eq_left hi0]
  have h2 :
      ∑ i ∈ Finset.range n,
        ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i),
          w j ((X ∩ W i) ∩ (W j ∩ W (p j))) =
      ∑ j ∈ Finset.Ico 1 n, w j (X ∩ (W j ∩ W (p j))) := by
    have hinner :
        ∑ i ∈ Finset.range n,
          ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i),
            w j ((X ∩ W i) ∩ (W j ∩ W (p j))) =
        ∑ i ∈ Finset.range n,
          ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i),
            w j (X ∩ (W j ∩ W (p j))) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hpj : p j = i := (Finset.mem_filter.mp hj).2
      rw [← hpj]
      congr 1
      ext x
      simp only [Finset.mem_inter]
      tauto
    rw [hinner]
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro j hj
    exact Finset.mem_range.mpr (lt_trans (hp j hj) (Finset.mem_Ico.mp hj).2)
  rw [h1, h2]

theorem Conjectures.Goldbach.Hpl18vTreeCost : (by
  classical
  exact
    ∀ (n : ℕ) (W : ℕ → Finset ℕ) (p : ℕ → ℕ), 0 < n →
    (∀ i ∈ Finset.Ico 1 n, p i < i ∧
      W i ∩ ((Finset.range i).biUnion W) ⊆ W (p i)) →
    let S := (Finset.range n).biUnion W
    let J := fun i : ℕ => W i ∩ W (p i)

    ∀ (F : ℕ → Finset (Finset ℕ)) (c : ℕ → Finset ℕ → ℤ),
    let ok := fun X : Finset ℕ => X ⊆ S ∧ ∀ i < n, X ∩ W i ∈ F i
    (∀ i < n, F i ⊆ (W i).powerset) → (∃ X, ok X) →
    ∃ (X : Finset ℕ) (w : ℕ → Finset ℕ → ℤ), ok X ∧
      ∀ i < n,
        let h := fun Y : Finset ℕ => c i Y + (if i = 0 then 0 else w i (Y ∩ J i)) -
          (∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i), w j (Y ∩ J j))
        ∀ Y ∈ F i, h (X ∩ W i) ≤ h Y) := by
  classical
  dsimp only
  intro n
  rcases n with _ | m
  · intro _ _ hn
    exact absurd hn (Nat.not_lt_zero 0)
  · induction m with
    | zero =>
      intro W p _ _ F c hF ⟨X0, hX0S, hX0F⟩
      have hne : (F 0).Nonempty := ⟨X0 ∩ W 0, hX0F 0 (Nat.zero_lt_one)⟩
      obtain ⟨X, hXF, hXmin⟩ := Finset.exists_min_image (F 0) (c 0) hne
      have hXW : X ⊆ W 0 := Finset.mem_powerset.mp (hF 0 Nat.zero_lt_one hXF)
      have hXinter : X ∩ W 0 = X := Finset.inter_eq_left.mpr hXW
      refine ⟨X, fun _ _ => 0, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr Nat.zero_lt_one, hXW hx⟩
      · intro i hi
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        rw [hXinter]
        exact hXF
      · intro i hi Y hY
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        have hIco : Finset.Ico 1 1 = ∅ := by simp
        simp only [ite_true, add_zero, hIco, Finset.filter_empty, Finset.sum_empty, sub_zero,
          hXinter]
        exact hXmin Y hY
    | succ m ih =>
      set n : ℕ := m + 1 with hn_def
      intro W p _ hp F c hF ⟨X0, hX0S, hX0F⟩
      have hn_pos : 0 < n := Nat.succ_pos m
      have hn_mem : n ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨hn_pos, Nat.lt_succ_self n⟩
      set k : ℕ := p n with hk_def
      have hk_lt : k < n := (hp n hn_mem).1
      have hsep : W n ∩ ((Finset.range n).biUnion W) ⊆ W k := (hp n hn_mem).2
      set Sn : Finset ℕ := (Finset.range n).biUnion W with hSn_def
      set J : ℕ → Finset ℕ := fun i => W i ∩ W (p i) with hJ_def
      have hWnSn : W n ∩ Sn = J n := tree_cost_inter_sep_eq hk_lt hsep
      have hJn_sub_Wn : J n ⊆ W n := Finset.inter_subset_left
      have hJn_sub_Wk : J n ⊆ W k := Finset.inter_subset_right
      have hJn_sub_Sn : J n ⊆ Sn := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, hJn_sub_Wk hx⟩
      -- Define fibers at leaf n and penalty M
      let G : Finset ℕ → Finset (Finset ℕ) := fun Z => (F n).filter (fun Y => Y ∩ J n = Z)
      let M : ℤ := 1 + 2 * ∑ i ∈ Finset.range (n + 1), ∑ Y ∈ F i, |c i Y|
      let wn : Finset ℕ → ℤ := fun Z =>
        if hG : (G Z).Nonempty then
          -((G Z).image (c n)).min' (hG.image (c n))
        else -M
      let c' : ℕ → Finset ℕ → ℤ := fun i Y =>
        if i = k then c k Y - wn (Y ∩ J n) else c i Y
      -- Check hypotheses for IH on n
      have hp' : ∀ i ∈ Finset.Ico 1 n, p i < i ∧
          W i ∩ ((Finset.range i).biUnion W) ⊆ W (p i) := by
        intro i hi
        exact hp i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
          Nat.lt_succ_of_lt (Finset.mem_Ico.mp hi).2⟩)
      have hF' : ∀ i < n, F i ⊆ (W i).powerset := fun i hi => hF i (Nat.lt_succ_of_lt hi)
      let X0' : Finset ℕ := X0 ∩ Sn
      have hX0'_ok : X0' ⊆ Sn ∧ ∀ i < n, X0' ∩ W i ∈ F i := by
        refine ⟨Finset.inter_subset_right, ?_⟩
        intro i hi
        have hWi_sub : W i ⊆ Sn := by
          intro x hx
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩
        have heq : X0' ∩ W i = X0 ∩ W i := by
          ext x
          simp only [X0', Finset.mem_inter]
          exact ⟨fun ⟨⟨hx0, _⟩, hwi⟩ => ⟨hx0, hwi⟩,
            fun ⟨hx0, hwi⟩ => ⟨⟨hx0, hWi_sub hwi⟩, hwi⟩⟩
        rw [heq]
        exact hX0F i (Nat.lt_succ_of_lt hi)
      -- Apply IH
      obtain ⟨X', w', ⟨hX'S, hX'F⟩, hX'opt⟩ := ih W p hn_pos hp' F c' hF' ⟨X0', hX0'_ok⟩
      -- Helper: total h' equals total c' equals total c minus wn(X ∩ Jn)
      have hsum_c' : ∀ Z : Finset ℕ,
          (∑ i ∈ Finset.range n,
            (c' i (Z ∩ W i) + (if i = 0 then 0 else w' i ((Z ∩ W i) ∩ J i)) -
              ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i), w' j ((Z ∩ W i) ∩ J j))) =
          (∑ i ∈ Finset.range n, c i (Z ∩ W i)) - wn (Z ∩ J n) := by
        intro Z
        have htele :
            (∑ i ∈ Finset.range n,
              (if i = 0 then (0 : ℤ) else w' i ((Z ∩ W i) ∩ J i))) =
            (∑ i ∈ Finset.range n,
              ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i), w' j ((Z ∩ W i) ∩ J j)) :=
          tree_cost_telescope (fun i hi => (hp' i hi).1) w' Z
        calc
          ∑ i ∈ Finset.range n,
              (c' i (Z ∩ W i) + (if i = 0 then 0 else w' i ((Z ∩ W i) ∩ J i)) -
                ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i), w' j ((Z ∩ W i) ∩ J j))
            = (∑ i ∈ Finset.range n, c' i (Z ∩ W i)) +
              (∑ i ∈ Finset.range n, (if i = 0 then (0 : ℤ) else w' i ((Z ∩ W i) ∩ J i))) -
              (∑ i ∈ Finset.range n,
                ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i), w' j ((Z ∩ W i) ∩ J j)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = ∑ i ∈ Finset.range n, c' i (Z ∩ W i) := by rw [htele, add_sub_cancel_right]
          _ = ∑ i ∈ Finset.range n,
                (c i (Z ∩ W i) - if i = k then wn ((Z ∩ W i) ∩ J n) else 0) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              by_cases hik : i = k
              · simp [c', hik]
              · simp [c', hik]
          _ = (∑ i ∈ Finset.range n, c i (Z ∩ W i)) -
                ∑ i ∈ Finset.range n, (if i = k then wn ((Z ∩ W i) ∩ J n) else 0) := by
              rw [Finset.sum_sub_distrib]
          _ = (∑ i ∈ Finset.range n, c i (Z ∩ W i)) - wn ((Z ∩ W k) ∩ J n) := by
              rw [Finset.sum_ite_eq' (Finset.range n) k]
              rw [ite_eq_left (Finset.mem_range.mpr hk_lt)]
          _ = (∑ i ∈ Finset.range n, c i (Z ∩ W i)) - wn (Z ∩ J n) := by
              congr 2
              ext x
              simp only [Finset.mem_inter]
              exact ⟨fun ⟨⟨hxZ, _⟩, hxJ⟩ => ⟨hxZ, hxJ⟩,
                fun ⟨hxZ, hxJ⟩ => ⟨⟨hxZ, hJn_sub_Wk hxJ⟩, hxJ⟩⟩
      -- Prove G (X' ∩ J n) is nonempty
      have hGX'_ne : (G (X' ∩ J n)).Nonempty := by
        by_contra hnot
        have hle_sum :
            (∑ i ∈ Finset.range n, c i (X' ∩ W i)) - wn (X' ∩ J n) ≤
            (∑ i ∈ Finset.range n, c i (X0' ∩ W i)) - wn (X0' ∩ J n) := by
          rw [← hsum_c' X', ← hsum_c' X0']
          refine Finset.sum_le_sum ?_
          intro i hi
          have hi_lt : i < n := Finset.mem_range.mp hi
          exact hX'opt i hi_lt (X0' ∩ W i) (hX0'_ok.2 i hi_lt)
        have hwnX' : wn (X' ∩ J n) = -M := dite_eq_right hnot
        have hY0_mem : X0 ∩ W n ∈ G (X0' ∩ J n) := by
          refine Finset.mem_filter.mpr ⟨hX0F n (Nat.lt_succ_self n), ?_⟩
          ext x
          simp only [X0', Finset.mem_inter]
          exact ⟨fun ⟨⟨hx0, _⟩, hxJ⟩ => ⟨⟨hx0, hJn_sub_Sn hxJ⟩, hxJ⟩,
            fun ⟨⟨hx0, _⟩, hxJ⟩ => ⟨⟨hx0, hJn_sub_Wn hxJ⟩, hxJ⟩⟩
        have hG0_ne : (G (X0' ∩ J n)).Nonempty := ⟨X0 ∩ W n, hY0_mem⟩
        have hwn0_le : -wn (X0' ∩ J n) ≤ c n (X0 ∩ W n) := by
          have hdef : wn (X0' ∩ J n) = -((G (X0' ∩ J n)).image (c n)).min' (hG0_ne.image (c n)) :=
            dite_eq_left hG0_ne
          rw [hdef, neg_neg]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem (c n) hY0_mem)
        have hterm_bound : ∀ i < n,
            c i (X0' ∩ W i) - c i (X' ∩ W i) ≤ 2 * ∑ Y ∈ F i, |c i Y| := by
          intro i hi
          have h1 : c i (X0' ∩ W i) ≤ ∑ Y ∈ F i, |c i Y| :=
            le_trans (le_abs_self _)
              (Finset.single_le_sum (f := fun Y => |c i Y|) (fun _ _ => abs_nonneg _)
                (hX0'_ok.2 i hi))
          have h2 : -c i (X' ∩ W i) ≤ ∑ Y ∈ F i, |c i Y| :=
            le_trans (neg_le_abs _)
              (Finset.single_le_sum (f := fun Y => |c i Y|) (fun _ _ => abs_nonneg _)
                (hX'F i hi))
          linarith
        have hn_bound : c n (X0 ∩ W n) ≤ 2 * ∑ Y ∈ F n, |c n Y| := by
          have h1 : c n (X0 ∩ W n) ≤ ∑ Y ∈ F n, |c n Y| :=
            le_trans (le_abs_self _)
              (Finset.single_le_sum (f := fun Y => |c n Y|) (fun _ _ => abs_nonneg _)
                (hX0F n (Nat.lt_succ_self n)))
          have h0 : (0 : ℤ) ≤ ∑ Y ∈ F n, |c n Y| :=
            Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          linarith
        have hsum_bound :
            (∑ i ∈ Finset.range n, (c i (X0' ∩ W i) - c i (X' ∩ W i))) ≤
            ∑ i ∈ Finset.range n, (2 * ∑ Y ∈ F i, |c i Y|) :=
          Finset.sum_le_sum (fun i hi => hterm_bound i (Finset.mem_range.mp hi))
        have hM_eq :
            M = 1 + (∑ i ∈ Finset.range n, (2 * ∑ Y ∈ F i, |c i Y|)) +
              2 * ∑ Y ∈ F n, |c n Y| := by
          simp only [M, Finset.sum_range_succ, mul_add, Finset.mul_sum]
          ring
        have hdiff_eq :
            (∑ i ∈ Finset.range n, c i (X0' ∩ W i)) - (∑ i ∈ Finset.range n, c i (X' ∩ W i)) =
            ∑ i ∈ Finset.range n, (c i (X0' ∩ W i) - c i (X' ∩ W i)) := by
          rw [Finset.sum_sub_distrib]
        rw [hwnX'] at hle_sum
        linarith
      -- Pick minimizer Yn in G (X' ∩ J n)
      have hmin_mem :
          ((G (X' ∩ J n)).image (c n)).min' (hGX'_ne.image (c n)) ∈
            (G (X' ∩ J n)).image (c n) :=
        Finset.min'_mem _ _
      obtain ⟨Yn, hYnG, hYnc⟩ := Finset.mem_image.mp hmin_mem
      have hYnF : Yn ∈ F n := (Finset.mem_filter.mp hYnG).1
      have hYnJ : Yn ∩ J n = X' ∩ J n := (Finset.mem_filter.mp hYnG).2
      have hYnW : Yn ⊆ W n := Finset.mem_powerset.mp (hF n (Nat.lt_succ_self n) hYnF)
      -- Glue X := X' ∪ Yn and extend w
      let X : Finset ℕ := X' ∪ Yn
      let w : ℕ → Finset ℕ → ℤ := fun j Z => if j = n then wn Z else w' j Z
      have hX_inter_lt : ∀ i < n, X ∩ W i = X' ∩ W i := by
        intro i hi
        ext x
        simp only [X, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx' | hxY, hWi⟩
          · exact ⟨hx', hWi⟩
          · have hxWnSn : x ∈ W n ∩ Sn :=
              Finset.mem_inter.mpr ⟨hYnW hxY,
                Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hWi⟩⟩
            have hxJn : x ∈ J n := hWnSn ▸ hxWnSn
            have hxX'J : x ∈ X' ∩ J n := hYnJ ▸ Finset.mem_inter.mpr ⟨hxY, hxJn⟩
            exact ⟨(Finset.mem_inter.mp hxX'J).1, hWi⟩
        · rintro ⟨hx', hWi⟩
          exact ⟨Or.inl hx', hWi⟩
      have hX_inter_n : X ∩ W n = Yn := by
        ext x
        simp only [X, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx' | hxY, hWn⟩
          · have hxWnSn : x ∈ W n ∩ Sn := Finset.mem_inter.mpr ⟨hWn, hX'S hx'⟩
            have hxJn : x ∈ J n := hWnSn ▸ hxWnSn
            have hxYnJ : x ∈ Yn ∩ J n := hYnJ.symm ▸ Finset.mem_inter.mpr ⟨hx', hxJn⟩
            exact (Finset.mem_inter.mp hxYnJ).1
          · exact hxY
        · intro hxY
          exact ⟨Or.inr hxY, hYnW hxY⟩
      -- Construct final witness
      refine ⟨X, w, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx' | hxY
        · rcases Finset.mem_biUnion.mp (hX'S hx') with ⟨i, hi, hWi⟩
          exact Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hWi⟩
        · exact Finset.mem_biUnion.mpr
            ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hYnW hxY⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
        · rw [hX_inter_lt i hi_lt]
          exact hX'F i hi_lt
        · rw [hX_inter_n]
          exact hYnF
      · intro i hi Y hY
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
        · -- Case i < n
          have hi_ne_n : i ≠ n := Nat.ne_of_lt hi_lt
          have hIco_split : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
            ext j
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          have hn_not_mem : n ∉ Finset.Ico 1 n := by simp
          have h_eq : ∀ Z : Finset ℕ,
              (c i Z + (if i = 0 then 0 else w i (Z ∩ J i)) -
                ∑ j ∈ (Finset.Ico 1 (n + 1)).filter (fun j => p j = i), w j (Z ∩ J j)) =
              (c' i Z + (if i = 0 then 0 else w' i (Z ∩ J i)) -
                ∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i), w' j (Z ∩ J j)) := by
            intro Z
            have hwi : w i (Z ∩ J i) = w' i (Z ∩ J i) := ite_eq_right hi_ne_n
            have hsum_old :
                (∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i), w j (Z ∩ J j)) =
                (∑ j ∈ (Finset.Ico 1 n).filter (fun j => p j = i), w' j (Z ∩ J j)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              have hj_ne : j ≠ n := Nat.ne_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
              exact ite_eq_right hj_ne
            by_cases hik : i = k
            · have hfilt :
                  (Finset.Ico 1 (n + 1)).filter (fun j => p j = i) =
                  insert n ((Finset.Ico 1 n).filter (fun j => p j = i)) := by
                rw [hIco_split, Finset.filter_insert, ite_eq_left hik.symm]
              have hn_not_filt : n ∉ (Finset.Ico 1 n).filter (fun j => p j = i) := by
                intro hmem
                exact hn_not_mem (Finset.mem_filter.mp hmem).1
              rw [hfilt, Finset.sum_insert hn_not_filt, hsum_old, hwi]
              have hwn_n : w n (Z ∩ J n) = wn (Z ∩ J n) := ite_eq_left rfl
              have hc'k : c' i Z = c i Z - wn (Z ∩ J n) := by
                simp only [c', hik, ↓reduceIte]
              rw [hwn_n, hc'k]
              ring
            · have hfilt :
                  (Finset.Ico 1 (n + 1)).filter (fun j => p j = i) =
                  (Finset.Ico 1 n).filter (fun j => p j = i) := by
                rw [hIco_split, Finset.filter_insert, ite_eq_right (Ne.symm hik)]
              rw [hfilt, hsum_old, hwi]
              have hc'i : c' i Z = c i Z := ite_eq_right hik
              rw [hc'i]
          rw [hX_inter_lt i hi_lt, h_eq (X' ∩ W i), h_eq Y]
          exact hX'opt i hi_lt Y hY
        · -- Case i = n
          have hn_ne_0 : n ≠ 0 := Nat.ne_of_gt hn_pos
          have hfilt_empty : (Finset.Ico 1 (n + 1)).filter (fun j => p j = n) = ∅ := by
            refine Finset.filter_eq_empty_iff.mpr ?_
            intro j hj
            have hpj_lt : p j < j := (hp j hj).1
            have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
            omega
          have hwn_n : ∀ Z : Finset ℕ, w n Z = wn Z := fun Z => ite_eq_left rfl
          simp only [ite_eq_right hn_ne_0, hfilt_empty, Finset.sum_empty, sub_zero, hwn_n, hX_inter_n]
          have hYn_val : c n Yn + wn (Yn ∩ J n) = 0 := by
            rw [hYnJ, show wn (X' ∩ J n) =
              -((G (X' ∩ J n)).image (c n)).min' (hGX'_ne.image (c n)) from dite_eq_left hGX'_ne]
            linarith [hYnc]
          have hGY_mem : Y ∈ G (Y ∩ J n) := Finset.mem_filter.mpr ⟨hY, rfl⟩
          have hGY_ne : (G (Y ∩ J n)).Nonempty := ⟨Y, hGY_mem⟩
          have hY_nonneg : 0 ≤ c n Y + wn (Y ∩ J n) := by
            rw [show wn (Y ∩ J n) =
              -((G (Y ∩ J n)).image (c n)).min' (hGY_ne.image (c n)) from dite_eq_left hGY_ne]
            have hle : ((G (Y ∩ J n)).image (c n)).min' (hGY_ne.image (c n)) ≤ c n Y :=
              Finset.min'_le _ _ (Finset.mem_image_of_mem (c n) hGY_mem)
            linarith
          linarith
