import Mathlib.Tactic

theorem Conjectures.Goldbach.Hpz75aOrbit : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (h : G) (b : ℕ),
      h ≠ 0 → b ≤ Fintype.card G →
      let m := Fintype.card G
      let d := addOrderOf h
      let c := m / d
      IsLeast {v : ℕ | ∃ S : Finset G, S.card = b ∧
        v = (S.filter fun x => x+h ∈ S).card}
        (max (b - c*(d/2)) (2*b - m))) := by
  classical
  intro G _ _ h b hh0 hb
  let m : ℕ := Fintype.card G
  let d : ℕ := addOrderOf h
  let c : ℕ := m / d
  let H : AddSubgroup G := AddSubgroup.zmultiples h
  let Q : Type := G ⧸ H
  let π : G →+ Q := QuotientAddGroup.mk' H
  change IsLeast {v : ℕ | ∃ S : Finset G, S.card = b ∧
      v = (S.filter fun x => x + h ∈ S).card}
      (max (b - c*(d/2)) (2*b - m))
  have hd_pos : 0 < d := by
    dsimp only [d]
    exact addOrderOf_pos h
  have hd_ne_one : d ≠ 1 := by
    intro hd1
    apply hh0
    have h1 : addOrderOf h = 1 := by simpa only [d] using hd1
    exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  have hd_ge2 : 2 ≤ d := by omega
  have hd_half_mul_le : 2 * (d / 2) ≤ d := by
    have h := Nat.div_add_mod d 2
    omega
  have hd_le_half : d ≤ 2 * (d / 2) + 1 := by
    have h := Nat.div_add_mod d 2
    have hmod := Nat.mod_lt d (by norm_num : 0 < 2)
    omega
  have hHcard : Fintype.card H = d := by
    dsimp only [H, d]
    exact Fintype.card_zmultiples
  have hm_eq : m = Fintype.card Q * d := by
    have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (s := H)
    calc
      m = Fintype.card G := rfl
      _ = Nat.card G := (Nat.card_eq_fintype_card).symm
      _ = Nat.card Q * Nat.card H := hq
      _ = Fintype.card Q * Fintype.card H := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      _ = Fintype.card Q * d := by rw [hHcard]
  have hQcard : Fintype.card Q = c := by
    dsimp only [c]
    rw [hm_eq, Nat.mul_div_cancel _ hd_pos]
  have hcd : c * d = m := by
    rw [← hQcard, hm_eq]
  have hx_order : IsOfFinAddOrder h := isOfFinAddOrder_of_finite h
  have hindex_inj : ∀ {j k : ℕ}, j < d → k < d → j • h = k • h → j = k := by
    intro j k hj hk hjk
    have h1 : finEquivZMultiples hx_order (⟨j, by simpa only [d] using hj⟩ : Fin (addOrderOf h)) =
        finEquivZMultiples hx_order (⟨k, by simpa only [d] using hk⟩ : Fin (addOrderOf h)) := by
      apply Subtype.ext
      simpa only [finEquivZMultiples_apply] using hjk
    have h2 : (⟨j, by simpa only [d] using hj⟩ : Fin (addOrderOf h)) =
        ⟨k, by simpa only [d] using hk⟩ := (finEquivZMultiples hx_order).injective h1
    simpa using congrArg Fin.val h2
  have hπ_ker : ∀ x : G, π x = 0 ↔ x ∈ H := by
    intro x
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
  have hπ_nsmul_h : ∀ j : ℕ, π (j • h) = 0 := by
    intro j
    apply (hπ_ker (j • h)).mpr
    dsimp only [H]
    exact AddSubgroup.nsmul_mem (AddSubgroup.zmultiples h)
      (by
        rw [AddSubgroup.mem_zmultiples_iff]
        exact ⟨1, by simp⟩) j
  have hπ_h : π h = 0 := by
    simpa using hπ_nsmul_h 1
  let a : Q → G := fun q => Quotient.out q
  have hπ_a : ∀ q : Q, π (a q) = q := by
    intro q
    dsimp only [a]
    change (QuotientAddGroup.mk' H) (Quotient.out q) = q
    rw [QuotientAddGroup.mk'_apply]
    exact QuotientAddGroup.out_eq' q
  let C : Q → Finset G := fun q => Finset.univ.filter (fun x : G => π x = q)
  have hC_mem (q : Q) (x : G) : x ∈ C q ↔ π x = q := by
    dsimp only [C]
    simp
  have hC_closed (q : Q) {x : G} (hx : x ∈ C q) : x + h ∈ C q := by
    rw [hC_mem] at hx ⊢
    rw [map_add, hx, hπ_h, add_zero]
  have hC_inj (q : Q) : Function.Injective (fun j : Fin d => a q + (j : ℕ) • h) := by
    intro j k hjk
    have h1 : (j : ℕ) • h = (k : ℕ) • h := add_left_cancel hjk
    have h2 : (j : ℕ) = (k : ℕ) := hindex_inj j.isLt k.isLt h1
    exact Fin.ext h2
  have hC_surj (q : Q) : ∀ x ∈ C q, ∃ j : Fin d, a q + (j : ℕ) • h = x := by
    intro x hx
    have hxq : π x = q := (hC_mem q x).mp hx
    have hmem : -a q + x ∈ H := by
      apply (hπ_ker (-a q + x)).mp
      rw [map_add, map_neg, hπ_a q, hxq]
      simp
    let y : H := ⟨-a q + x, hmem⟩
    obtain ⟨j, hj⟩ := (finEquivZMultiples hx_order).surjective y
    refine ⟨j, ?_⟩
    have hval : (j : ℕ) • h = -a q + x := by
      have h := congrArg Subtype.val hj
      simpa [y, finEquivZMultiples_apply] using h
    calc
      a q + (j : ℕ) • h = a q + (-a q + x) := by rw [hval]
      _ = x := by abel
  have hC_card (q : Q) : (C q).card = d := by
    have hset : C q = Finset.univ.image (fun j : Fin d => a q + (j : ℕ) • h) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := hC_surj q x hx
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rw [hC_mem]
        rw [map_add, hπ_a q, hπ_nsmul_h j, add_zero]
    calc
      (C q).card = (Finset.univ.image (fun j : Fin d => a q + (j : ℕ) • h)).card := by rw [hset]
      _ = (Finset.univ : Finset (Fin d)).card :=
            Finset.card_image_of_injective _ (hC_inj q)
      _ = d := by rw [Finset.card_univ, Fintype.card_fin]
  have hC_closed_neg (q : Q) {x : G} (hx : x ∈ C q) : x - h ∈ C q := by
    rw [hC_mem] at hx ⊢
    rw [map_sub, hx, hπ_h, sub_zero]
  let h0 : ℕ := d / 2
  have h2h0 : 2 * h0 ≤ d := by
    dsimp only [h0]
    exact hd_half_mul_le
  have hle_h0 : d ≤ 2 * h0 + 1 := by
    dsimp only [h0]
    exact hd_le_half
  have h0_pos : 0 < h0 := by
    dsimp only [h0]
    have h1 : 1 ≤ d / 2 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by omega)
    omega
  let evenSet : G → ℕ → Finset G := fun a t =>
    Finset.univ.image (fun j : Fin t => a + (2 * (j : ℕ)) • h)
  have heven_inj : ∀ (a : G) (t : ℕ), t ≤ h0 →
      Function.Injective (fun j : Fin t => a + (2 * (j : ℕ)) • h) := by
    intro a t ht j k hjk
    have h1 : (2 * (j : ℕ)) • h = (2 * (k : ℕ)) • h := add_left_cancel hjk
    have hj2 : 2 * (j : ℕ) < d := by
      have hj : (j : ℕ) < h0 := lt_of_lt_of_le j.isLt ht
      omega
    have hk2 : 2 * (k : ℕ) < d := by
      have hk : (k : ℕ) < h0 := lt_of_lt_of_le k.isLt ht
      omega
    have h2 : 2 * (j : ℕ) = 2 * (k : ℕ) := hindex_inj hj2 hk2 h1
    exact Fin.ext (by omega)
  have heven_card : ∀ (a : G) (t : ℕ), t ≤ h0 → (evenSet a t).card = t := by
    intro a t ht
    dsimp only [evenSet]
    rw [Finset.card_image_of_injective _ (heven_inj a t ht), Finset.card_univ, Fintype.card_fin]
  have heven_subset : ∀ (a : G) (t : ℕ) (x : G), x ∈ evenSet a t → π x = π a := by
    intro a t x hx
    dsimp only [evenSet] at hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [map_add, hπ_nsmul_h (2 * (j : ℕ)), add_zero]
  have heven_indep : ∀ (a : G) (t : ℕ), t ≤ h0 →
      ∀ x ∈ evenSet a t, x + h ∉ evenSet a t := by
    intro a t ht x hx hxh
    dsimp only [evenSet] at hx hxh
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hxh with ⟨k, _, hk⟩
    have hEq : a + (2 * (k : ℕ)) • h = a + ((2 * (j : ℕ)) • h + h) := by
      rw [← add_assoc]
      exact hk
    have hEq2 : a + (2 * (k : ℕ)) • h = a + (2 * (j : ℕ) + 1) • h := by
      rw [hEq]
      congr 1
      rw [add_nsmul, one_nsmul]
    have hns : (2 * (k : ℕ)) • h = (2 * (j : ℕ) + 1) • h := add_left_cancel hEq2
    have hk2 : 2 * (k : ℕ) < d := by
      have hklt : (k : ℕ) < h0 := lt_of_lt_of_le k.isLt ht
      omega
    have hjodd : 2 * (j : ℕ) + 1 < d := by
      have hjlt : (j : ℕ) < h0 := lt_of_lt_of_le j.isLt ht
      omega
    have hnum : 2 * (k : ℕ) = 2 * (j : ℕ) + 1 := hindex_inj hk2 hjodd hns
    omega
  have hcycle_bound : ∀ (Cset Sset : Finset G), Cset.card = d → Sset ⊆ Cset →
      (∀ x ∈ Cset, x + h ∈ Cset) →
      2 * Sset.card ≤ (Sset.filter (fun x => x + h ∈ Sset)).card + d ∧
        Sset.card ≤ (Sset.filter (fun x => x + h ∈ Sset)).card + d / 2 := by
    intro Cset Sset hCcard hSC hclosed
    let e := (Sset.filter (fun x => x + h ∈ Sset)).card
    let R := Sset.filter (fun x => x + h ∉ Sset)
    have hpart : e + R.card = Sset.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Sset)
        (p := fun x => x + h ∈ Sset)
      simpa [e, R] using h
    have himg_inj : Function.Injective (fun x : G => x + h) := by
      intro x y hxy
      exact add_right_cancel hxy
    have hR_C : R ⊆ Cset := by
      intro x hx
      exact hSC (Finset.mem_filter.mp hx).1
    have hR_le_d : R.card ≤ d := by
      rw [← hCcard]
      exact Finset.card_le_card hR_C
    have hS_le_d : Sset.card ≤ d := by
      rw [← hCcard]
      exact Finset.card_le_card hSC
    have hsub1 : R.image (fun x : G => x + h) ⊆ Cset \ Sset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxR, rfl⟩
      have hxS : x ∈ Sset := (Finset.mem_filter.mp hxR).1
      have hxnot : x + h ∉ Sset := (Finset.mem_filter.mp hxR).2
      have hxC : x ∈ Cset := hSC hxS
      have hxC' : x + h ∈ Cset := hclosed x hxC
      exact Finset.mem_sdiff.mpr ⟨hxC', hxnot⟩
    have hle1 : R.card ≤ (Cset \ Sset).card := by
      rw [← Finset.card_image_of_injective R himg_inj]
      exact Finset.card_le_card hsub1
    have hdiff1 : (Cset \ Sset).card = d - Sset.card := by
      rw [Finset.card_sdiff_of_subset hSC, hCcard]
    have h1 : R.card ≤ d - Sset.card := by
      rw [← hdiff1]
      exact hle1
    have hsub2 : R.image (fun x : G => x + h) ⊆ Cset \ R := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxR, rfl⟩
      have hxS : x ∈ Sset := (Finset.mem_filter.mp hxR).1
      have hxnot : x + h ∉ Sset := (Finset.mem_filter.mp hxR).2
      have hxC : x ∈ Cset := hSC hxS
      have hxC' : x + h ∈ Cset := hclosed x hxC
      have hxnotR : x + h ∉ R := by
        intro hx
        exact hxnot (Finset.mem_filter.mp hx).1
      exact Finset.mem_sdiff.mpr ⟨hxC', hxnotR⟩
    have hle2 : R.card ≤ (Cset \ R).card := by
      rw [← Finset.card_image_of_injective R himg_inj]
      exact Finset.card_le_card hsub2
    have hdiff2 : (Cset \ R).card = d - R.card := by
      rw [Finset.card_sdiff_of_subset hR_C, hCcard]
    have h2 : R.card ≤ d - R.card := by
      rw [← hdiff2]
      exact hle2
    constructor
    · have h1add : R.card + Sset.card ≤ d :=
        (Nat.le_sub_iff_add_le hS_le_d).mp h1
      omega
    · have h2add : R.card + R.card ≤ d :=
        (Nat.le_sub_iff_add_le hR_le_d).mp h2
      have hRdiv : R.card ≤ d / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        omega
      omega
  have hcomp_edges : ∀ (Cset Tset : Finset G), Cset.card = d → Tset ⊆ Cset →
      (∀ x ∈ Cset, x + h ∈ Cset) → (∀ x ∈ Cset, x - h ∈ Cset) →
      (∀ x ∈ Tset, x + h ∉ Tset) →
      (Cset \ Tset).card = d - Tset.card ∧
        ((Cset \ Tset).filter (fun x => x + h ∈ Cset \ Tset)).card =
          d - 2 * Tset.card := by
    intro Cset Tset hCcard hTC hplus hminus hind
    let U := Cset \ Tset
    let B := U.filter (fun x => x + h ∈ Tset)
    have hUcard : U.card = d - Tset.card := by
      dsimp only [U]
      rw [Finset.card_sdiff_of_subset hTC, hCcard]
    have hTle : Tset.card ≤ d := by
      rw [← hCcard]
      exact Finset.card_le_card hTC
    have hinj : Function.Injective (fun y : G => y - h) := by
      intro y1 y2 hy
      have h := congrArg (fun z : G => z + h) hy
      simpa [sub_add_cancel] using h
    have hBcard : B.card = Tset.card := by
      have hBeq : B = Tset.image (fun y : G => y - h) := by
        ext x
        constructor
        · intro hx
          have hxT : x + h ∈ Tset := (Finset.mem_filter.mp hx).2
          exact Finset.mem_image.mpr ⟨x + h, hxT, by abel⟩
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨y, hyT, rfl⟩
          have hyC : y ∈ Cset := hTC hyT
          have hsubC : y - h ∈ Cset := hminus y hyC
          have hnotT : y - h ∉ Tset := by
            intro hmem
            have hnot := hind (y - h) hmem
            exact hnot (by simpa [sub_add_cancel] using hyT)
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsubC, hnotT⟩, ?_⟩
          simpa [sub_add_cancel] using hyT
      rw [hBeq, Finset.card_image_of_injective _ hinj]
    have hfilter : U.filter (fun x => x + h ∈ U) =
        U.filter (fun x => x + h ∉ Tset) := by
      apply Finset.filter_congr
      intro x hx
      have hxU : x ∈ U := hx
      have hxC : x ∈ Cset := (Finset.mem_sdiff.mp hxU).1
      have hxC' : x + h ∈ Cset := hplus x hxC
      constructor
      · intro hxU' hxT
        exact (Finset.mem_sdiff.mp hxU').2 hxT
      · intro hxT
        exact Finset.mem_sdiff.mpr ⟨hxC', hxT⟩
    have hsplit : Tset.card + (U.filter (fun x => x + h ∈ U)).card = U.card := by
      have h := Finset.card_filter_add_card_filter_not (s := U)
        (p := fun x => x + h ∈ Tset)
      rw [← hfilter] at h
      rwa [hBcard] at h
    have hsum : Tset.card + (U.filter (fun x => x + h ∈ U)).card + Tset.card = d := by
      rw [hsplit, hUcard, Nat.sub_add_cancel hTle]
    constructor
    · exact hUcard
    · dsimp only [U] at hsum ⊢
      omega
  have sum_min_alloc : ∀ (K c r : ℕ), r ≤ c * K →
      (∑ i ∈ Finset.range c, min K (r - i * K)) = r := by
    intro K c r hr
    induction c generalizing r with
    | zero =>
        simp only [Nat.zero_mul, nonpos_iff_eq_zero] at hr
        simp [hr]
    | succ c ih =>
        rw [Finset.sum_range_succ]
        by_cases hle : r ≤ c * K
        · have hzero : r - c * K = 0 := by omega
          have hlast : min K (r - c * K) = 0 := by simp [hzero]
          rw [hlast, add_zero]
          exact ih r hle
        · have hgt : c * K < r := by omega
          have hbound : r ≤ c * K + K := by
            have h := hr
            rw [add_mul, one_mul] at h
            exact h
          have hleK : r - c * K ≤ K := by omega
          have hlast : min K (r - c * K) = r - c * K := min_eq_right hleK
          rw [hlast]
          have hfirst : (∑ i ∈ Finset.range c, min K (r - i * K)) = c * K := by
            calc
              (∑ i ∈ Finset.range c, min K (r - i * K)) =
                  ∑ i ∈ Finset.range c, K := by
                apply Finset.sum_congr rfl
                intro i hi
                have hi_lt : i < c := Finset.mem_range.mp hi
                have hi_le : i + 1 ≤ c := Nat.succ_le_of_lt hi_lt
                have hmul : i * K + K ≤ c * K := by
                  have h := Nat.mul_le_mul_right K hi_le
                  simpa [Nat.succ_mul] using h
                have hge : K ≤ r - i * K := by omega
                exact min_eq_left hge
              _ = c * K := by
                rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
          rw [hfirst]
          omega
  have sum_min_alloc_fin : ∀ (K c r : ℕ), r ≤ c * K →
      (∑ i : Fin c, min K (r - (i : ℕ) * K)) = r := by
    intro K c r hr
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => min K (r - i * K)) c]
    exact sum_min_alloc K c r hr
  have sum_ind_range : ∀ (n M : ℕ), M ≤ n →
      (∑ i ∈ Finset.range n, (if i < M then (1 : ℕ) else 0)) = M := by
    intro n M hM
    induction n generalizing M with
    | zero =>
        simp only [nonpos_iff_eq_zero] at hM
        simp [hM]
    | succ n ih =>
        rw [Finset.sum_range_succ]
        by_cases h : M ≤ n
        · have hnot : ¬ n < M := by omega
          simp [hnot, ih M h]
        · have hMeq : M = n + 1 := by omega
          have hfirst : (∑ i ∈ Finset.range n,
              (if i < M then (1 : ℕ) else 0)) = n := by
            calc
              (∑ i ∈ Finset.range n, (if i < M then (1 : ℕ) else 0)) =
                  ∑ i ∈ Finset.range n, (1 : ℕ) := by
                apply Finset.sum_congr rfl
                intro i hi
                have hi_lt : i < n := Finset.mem_range.mp hi
                have him : i < M := by omega
                simp [him]
              _ = n := by simp
          rw [hfirst, hMeq]
          have hn : n < n + 1 := by omega
          simp [hn]
  have sum_ind_fin : ∀ (n M : ℕ), M ≤ n →
      (∑ i : Fin n, (if (i : ℕ) < M then (1 : ℕ) else 0)) = M := by
    intro n M hM
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < M then (1 : ℕ) else 0) n]
    exact sum_ind_range n M hM
  let eQ : Q ≃ Fin c := Fintype.equivFinOfCardEq hQcard
  let idx : Q → Fin c := fun q => eQ q
  have hsum_ind_Q : ∀ M : ℕ, M ≤ c →
      (∑ q : Q, (if (idx q : ℕ) < M then (1 : ℕ) else 0)) = M := by
    intro M hM
    have h := Fintype.sum_equiv eQ
      (fun q : Q => if (idx q : ℕ) < M then (1 : ℕ) else 0)
      (fun i : Fin c => if (i : ℕ) < M then (1 : ℕ) else 0)
      (by intro q; rfl)
    rw [h]
    exact sum_ind_fin c M hM
  have hsum_min_Q : ∀ (K R : ℕ), R ≤ c * K →
      (∑ q : Q, min K (R - (idx q : ℕ) * K)) = R := by
    intro K R hR
    have h := Fintype.sum_equiv eQ
      (fun q : Q => min K (R - (idx q : ℕ) * K))
      (fun i : Fin c => min K (R - (i : ℕ) * K))
      (by intro q; rfl)
    rw [h]
    exact sum_min_alloc_fin K c R hR
  have hcard_fiber_sum : ∀ S : Finset G,
      (∑ q : Q, (S.filter (fun x => π x = q)).card) = S.card := by
    intro S
    have h := Finset.sum_fiberwise (s := S) (g := π) (f := fun _ : G => (1 : ℕ))
    simpa only [Finset.card_eq_sum_ones] using h
  have hT_fiber_sum : ∀ S : Finset G,
      (∑ q : Q, ((S.filter (fun x => π x = q)).filter (fun x => x + h ∈ S)).card) =
        (S.filter (fun x => x + h ∈ S)).card := by
    intro S
    have h := Finset.sum_fiberwise (s := S) (g := π)
      (f := fun x : G => if x + h ∈ S then (1 : ℕ) else 0)
    simpa only [Finset.sum_boole, Nat.cast_id] using h
  have hLower : ∀ S : Finset G, S.card = b →
      max (b - c * (d / 2)) (2 * b - m) ≤
        (S.filter (fun x => x + h ∈ S)).card := by
    intro S hScard
    let Sq : Q → Finset G := fun q => S.filter (fun x => π x = q)
    let e : Q → ℕ := fun q => ((Sq q).filter (fun x => x + h ∈ S)).card
    have hS_sum : (∑ q : Q, (Sq q).card) = b := by
      rw [hcard_fiber_sum S, hScard]
    have hT_sum : (∑ q : Q, e q) = (S.filter (fun x => x + h ∈ S)).card := by
      simpa only [e, Sq] using hT_fiber_sum S
    have heq : ∀ q : Q, e q = ((Sq q).filter (fun x => x + h ∈ Sq q)).card := by
      intro q
      dsimp only [e]
      congr 1
      apply Finset.filter_congr
      intro x hx
      have hxq : π x = q := (Finset.mem_filter.mp hx).2
      constructor
      · intro hxS
        refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
        rw [map_add, hxq, hπ_h, add_zero]
      · intro hx
        exact (Finset.mem_filter.mp hx).1
    have hSq_sub_C : ∀ q : Q, Sq q ⊆ C q := by
      intro q x hx
      rw [hC_mem]
      exact (Finset.mem_filter.mp hx).2
    have hper1 : ∀ q : Q, 2 * (Sq q).card ≤ e q + d := by
      intro q
      have h := (hcycle_bound (C q) (Sq q) (hC_card q) (hSq_sub_C q)
        (fun x hx => hC_closed q hx)).1
      rw [heq q]
      exact h
    have hper2 : ∀ q : Q, (Sq q).card ≤ e q + d / 2 := by
      intro q
      have h := (hcycle_bound (C q) (Sq q) (hC_card q) (hSq_sub_C q)
        (fun x hx => hC_closed q hx)).2
      rw [heq q]
      exact h
    have hsum1 : 2 * b ≤ (S.filter (fun x => x + h ∈ S)).card + m := by
      calc
        2 * b = 2 * (∑ q : Q, (Sq q).card) := by rw [hS_sum]
        _ = ∑ q : Q, 2 * (Sq q).card := by rw [Finset.mul_sum]
        _ ≤ ∑ q : Q, (e q + d) := Finset.sum_le_sum (fun q _ => hper1 q)
        _ = (∑ q : Q, e q) + ∑ q : Q, d := by rw [Finset.sum_add_distrib]
        _ = (S.filter (fun x => x + h ∈ S)).card + m := by
              rw [hT_sum, Finset.sum_const, Finset.card_univ, hQcard, Nat.nsmul_eq_mul, hcd]
    have hsum2 : b ≤ (S.filter (fun x => x + h ∈ S)).card + c * (d / 2) := by
      calc
        b = ∑ q : Q, (Sq q).card := hS_sum.symm
        _ ≤ ∑ q : Q, (e q + d / 2) := Finset.sum_le_sum (fun q _ => hper2 q)
        _ = (∑ q : Q, e q) + ∑ q : Q, d / 2 := by rw [Finset.sum_add_distrib]
        _ = (S.filter (fun x => x + h ∈ S)).card + c * (d / 2) := by
              rw [hT_sum, Finset.sum_const, Finset.card_univ, hQcard, Nat.nsmul_eq_mul]
    have h2b : 2 * b - m ≤ (S.filter (fun x => x + h ∈ S)).card :=
      Nat.sub_le_iff_le_add.mpr hsum1
    have hb : b - c * (d / 2) ≤ (S.filter (fun x => x + h ∈ S)).card :=
      Nat.sub_le_iff_le_add.mpr hsum2
    exact max_le hb h2b
  have hbuild : ∀ (s : Q → ℕ), (∀ q, s q ≤ d) →
      ∃ S : Finset G, S.card = (∑ q : Q, s q) ∧
        (S.filter (fun x => x + h ∈ S)).card =
          (∑ q : Q, if s q ≤ h0 then 0 else 2 * s q - d) := by
    intro s hs
    let Sq : Q → Finset G := fun q =>
      if s q ≤ h0 then evenSet (a q) (s q) else C q \ evenSet (a q) (d - s q)
    have heven_sub_C : ∀ (q : Q) (t : ℕ), evenSet (a q) t ⊆ C q := by
      intro q t x hx
      rw [hC_mem]
      exact (heven_subset (a q) t x hx).trans (hπ_a q)
    have hcard : ∀ q : Q, (Sq q).card = s q := by
      intro q
      by_cases hsq : s q ≤ h0
      · dsimp only [Sq]
        simp only [hsq, ite_true]
        exact heven_card (a q) (s q) hsq
      · have hds : d - s q ≤ h0 := by omega
        have hsub_even : evenSet (a q) (d - s q) ⊆ C q := heven_sub_C q (d - s q)
        dsimp only [Sq]
        simp only [hsq, ite_false]
        rw [Finset.card_sdiff_of_subset hsub_even, hC_card q, heven_card (a q) (d - s q) hds]
        exact Nat.sub_sub_self (hs q)
    have hsub : ∀ q : Q, Sq q ⊆ C q := by
      intro q
      by_cases hsq : s q ≤ h0
      · dsimp only [Sq]
        simp only [hsq, ite_true]
        exact heven_sub_C q (s q)
      · dsimp only [Sq]
        simp only [hsq, ite_false]
        exact Finset.sdiff_subset
    have hedge : ∀ q : Q,
        ((Sq q).filter (fun x => x + h ∈ Sq q)).card =
          (if s q ≤ h0 then 0 else 2 * s q - d) := by
      intro q
      by_cases hsq : s q ≤ h0
      · simp only [hsq, ite_true]
        have hempty : (Sq q).filter (fun x => x + h ∈ Sq q) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro x hx
          dsimp only [Sq] at hx ⊢
          simp only [hsq, ite_true] at hx ⊢
          exact heven_indep (a q) (s q) hsq x hx
        rw [hempty]
        simp
      · simp only [hsq, ite_false]
        have hds : d - s q ≤ h0 := by omega
        have hsub_even : evenSet (a q) (d - s q) ⊆ C q := heven_sub_C q (d - s q)
        have hcomp := (hcomp_edges (C q) (evenSet (a q) (d - s q)) (hC_card q)
          hsub_even (fun x hx => hC_closed q hx)
          (fun x hx => hC_closed_neg q hx)
          (heven_indep (a q) (d - s q) hds)).2
        dsimp only [Sq]
        simp only [hsq, ite_false]
        rw [hcomp, heven_card (a q) (d - s q) hds]
        have h2t_le : 2 * (d - s q) ≤ d := by omega
        have h2s_ge : d ≤ 2 * s q := by omega
        have hZ : ((d - 2 * (d - s q) : ℕ) : ℤ) = ((2 * s q - d : ℕ) : ℤ) := by
          rw [Nat.cast_sub h2t_le, Nat.cast_sub h2s_ge]
          push_cast
          rw [Nat.cast_sub (hs q)]
          ring
        exact_mod_cast hZ
    let S : Finset G := Finset.univ.biUnion Sq
    have hC_disj : ∀ q q' : Q, q ≠ q' → Disjoint (C q) (C q') := by
      intro q q' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h1 : π x = q := (hC_mem q x).mp hx
      have h2 : π x = q' := (hC_mem q' x).mp hx'
      exact hne (h1.symm.trans h2)
    have hpair : Set.PairwiseDisjoint ((Finset.univ : Finset Q) : Set Q) Sq := by
      intro q _ q' _ hne
      exact (hC_disj q q' hne).mono (hsub q) (hsub q')
    have hSq_sub_S : ∀ q : Q, Sq q ⊆ S := by
      intro q x hx
      dsimp only [S]
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hx⟩
    have hS_card : S.card = ∑ q : Q, s q := by
      dsimp only [S]
      rw [Finset.card_biUnion hpair]
      apply Finset.sum_congr rfl
      intro q hq
      exact hcard q
    have hS_fibs : ∀ q : Q, S.filter (fun x => π x = q) = Sq q := by
      intro q
      ext x
      constructor
      · intro hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxq : π x = q := (Finset.mem_filter.mp hx).2
        dsimp only [S] at hxS
        rcases Finset.mem_biUnion.mp hxS with ⟨q', _, hx'⟩
        have hq' : π x = q' := (hC_mem q' x).mp (hsub q' hx')
        have hqeq : q' = q := hq'.symm.trans hxq
        rw [hqeq] at hx'
        exact hx'
      · intro hx
        refine Finset.mem_filter.mpr ⟨hSq_sub_S q hx, ?_⟩
        exact (hC_mem q x).mp (hsub q hx)
    have hS_T : (S.filter (fun x => x + h ∈ S)).card =
        (∑ q : Q, if s q ≤ h0 then 0 else 2 * s q - d) := by
      rw [← hT_fiber_sum S]
      apply Finset.sum_congr rfl
      intro q hq
      have h1 : S.filter (fun x => π x = q) = Sq q := hS_fibs q
      rw [h1]
      have h2 : (Sq q).filter (fun x => x + h ∈ S) =
          (Sq q).filter (fun x => x + h ∈ Sq q) := by
        apply Finset.filter_congr
        intro x hx
        have hxq : π x = q := (hC_mem q x).mp (hsub q hx)
        constructor
        · intro hxS
          have hmem : x + h ∈ S.filter (fun y => π y = q) := by
            refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
            rw [map_add, hxq, hπ_h, add_zero]
          simpa [hS_fibs q] using hmem
        · intro hxSq
          exact hSq_sub_S q hxSq
      rw [h2, hedge q]
    exact ⟨S, hS_card, hS_T⟩
  have hAttain : ∃ S : Finset G, S.card = b ∧
      (S.filter (fun x => x + h ∈ S)).card =
        max (b - c * (d / 2)) (2 * b - m) := by
    by_cases hbA : b ≤ c * h0
    · let s : Q → ℕ := fun q => min h0 (b - (idx q : ℕ) * h0)
      have hs_le : ∀ q, s q ≤ d := by
        intro q
        have h1 : s q ≤ h0 := min_le_left _ _
        have h0d : h0 ≤ d := by omega
        exact le_trans h1 h0d
      have hsum : (∑ q : Q, s q) = b := by
        dsimp only [s]
        exact hsum_min_Q h0 b hbA
      have hcost : (∑ q : Q, (if s q ≤ h0 then 0 else 2 * s q - d)) = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have h1 : s q ≤ h0 := min_le_left _ _
        simp [h1]
      obtain ⟨S, hS_card, hS_T⟩ := hbuild s hs_le
      have hcard : S.card = b := by rw [hS_card, hsum]
      have hT : (S.filter (fun x => x + h ∈ S)).card = 0 := by rw [hS_T, hcost]
      have hle : (S.filter (fun x => x + h ∈ S)).card ≤
          max (b - c * (d / 2)) (2 * b - m) := by
        rw [hT]
        exact Nat.zero_le _
      have hge := hLower S hcard
      exact ⟨S, hcard, le_antisymm hle hge⟩
    · have hcb : c * h0 < b := by omega
      let r : ℕ := b - c * h0
      have hr_pos : 0 < r := by dsimp only [r]; omega
      have hb_split : b = c * h0 + r := by dsimp only [r]; omega
      let cap : ℕ := d - (h0 + 1)
      have hcap_d : d = h0 + 1 + cap := by dsimp only [cap]; omega
      have hcd_exp : c * d = c * h0 + c * cap + c := by rw [hcap_d]; ring
      have hb_le_cd : b ≤ c * d := by rw [hcd]; exact hb
      have hr_le : r ≤ c * cap + c := by omega
      have hrem_le : r - c ≤ c * cap := by omega
      let t : Q → ℕ := fun q =>
        (if (idx q : ℕ) < min r c then 1 else 0) +
          min cap (r - c - (idx q : ℕ) * cap)
      let s : Q → ℕ := fun q => h0 + t q
      have hs_le : ∀ q, s q ≤ d := by
        intro q
        dsimp only [s, t]
        have hind : (if (idx q : ℕ) < min r c then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        have hmin : min cap (r - c - (idx q : ℕ) * cap) ≤ cap := min_le_left _ _
        omega
      have hmin_add : min r c + (r - c) = r := by
        by_cases hrc : r ≤ c
        · have h1 : min r c = r := min_eq_left hrc
          have h2 : r - c = 0 := by omega
          omega
        · have hcr : c ≤ r := le_of_lt (lt_of_not_ge hrc)
          have h1 : min r c = c := min_eq_right hcr
          omega
      have hsum_t : (∑ q : Q, t q) = r := by
        dsimp only [t]
        rw [Finset.sum_add_distrib]
        have h1 : (∑ q : Q, (if (idx q : ℕ) < min r c then (1 : ℕ) else 0)) =
            min r c := hsum_ind_Q (min r c) (min_le_right r c)
        have h2 : (∑ q : Q, min cap (r - c - (idx q : ℕ) * cap)) = r - c :=
          hsum_min_Q cap (r - c) hrem_le
        rw [h1, h2]
        exact hmin_add
      have hsum : (∑ q : Q, s q) = b := by
        dsimp only [s]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hQcard,
          Nat.nsmul_eq_mul, hsum_t]
        omega
      obtain ⟨S, hS_card, hS_T⟩ := hbuild s hs_le
      have hcard : S.card = b := by rw [hS_card, hsum]
      have hge := hLower S hcard
      by_cases hrc : r ≤ c
      · have hminrc : min r c = r := min_eq_left hrc
        have hzero_rc : r - c = 0 := by omega
        have ht_eq : ∀ q, t q = (if (idx q : ℕ) < r then 1 else 0) := by
          intro q
          dsimp only [t]
          simp [hminrc, hzero_rc]
        have hcost : (∑ q : Q, (if s q ≤ h0 then 0 else 2 * s q - d)) =
            r * (2 * (h0 + 1) - d) := by
          have hsumC : (∑ q : Q,
              (if (idx q : ℕ) < r then (2 * (h0 + 1) - d) else 0)) =
              (2 * (h0 + 1) - d) * r := by
            calc
              (∑ q : Q, (if (idx q : ℕ) < r then (2 * (h0 + 1) - d) else 0))
                  = ∑ q : Q, (2 * (h0 + 1) - d) *
                      (if (idx q : ℕ) < r then (1 : ℕ) else 0) := by
                    apply Finset.sum_congr rfl
                    intro q hq
                    by_cases hcond : (idx q : ℕ) < r <;> simp [hcond]
              _ = (2 * (h0 + 1) - d) *
                    (∑ q : Q, (if (idx q : ℕ) < r then (1 : ℕ) else 0)) := by
                    rw [Finset.mul_sum]
              _ = (2 * (h0 + 1) - d) * r := by rw [hsum_ind_Q r hrc]
          calc
            (∑ q : Q, (if s q ≤ h0 then 0 else 2 * s q - d))
                = ∑ q : Q,
                    (if (idx q : ℕ) < r then (2 * (h0 + 1) - d) else 0) := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  have hsq : s q = h0 + (if (idx q : ℕ) < r then 1 else 0) := by
                    dsimp only [s]
                    rw [ht_eq q]
                  by_cases hcond : (idx q : ℕ) < r
                  · have hnot : ¬ h0 + 1 ≤ h0 := by omega
                    simp [hsq, hcond, hnot]
                  · simp [hsq, hcond]
            _ = (2 * (h0 + 1) - d) * r := hsumC
            _ = r * (2 * (h0 + 1) - d) := by rw [mul_comm]
        have hcost_le : r * (2 * (h0 + 1) - d) ≤
            max (b - c * (d / 2)) (2 * b - m) := by
          have hd_cases : d = 2 * h0 ∨ d = 2 * h0 + 1 := by omega
          rcases hd_cases with hd_even | hd_odd
          · have hC : 2 * (h0 + 1) - d = 2 := by omega
            have h2bm : 2 * b - m = 2 * r := by
              have hm_even : m = c * (2 * h0) := by rw [← hcd, hd_even]
              have h2b : 2 * b = m + 2 * r := by
                rw [hb_split, hm_even]
                ring
              rw [h2b, Nat.add_sub_cancel_left]
            rw [hC, mul_comm r 2]
            rw [← h2bm]
            exact le_max_right _ _
          · have hC : 2 * (h0 + 1) - d = 1 := by omega
            have hbminus : b - c * (d / 2) = r := by
              change b - c * h0 = r
              rw [hb_split, Nat.add_sub_cancel_left]
            rw [hC, mul_one]
            rw [← hbminus]
            exact le_max_left _ _
        have hT_le : (S.filter (fun x => x + h ∈ S)).card ≤
            max (b - c * (d / 2)) (2 * b - m) := by
          rw [hS_T, hcost]
          exact hcost_le
        exact ⟨S, hcard, le_antisymm hT_le hge⟩
      · have hcr : c < r := by omega
        have hminrc : min r c = c := min_eq_right (le_of_lt hcr)
        have hs_gt : ∀ q, h0 < s q := by
          intro q
          dsimp only [s, t]
          have hind : (if (idx q : ℕ) < min r c then 1 else 0) = 1 := by
            rw [hminrc]
            have hlt : (idx q : ℕ) < c := (idx q).isLt
            simp [hlt]
          omega
        have hcost : (∑ q : Q, (if s q ≤ h0 then 0 else 2 * s q - d)) =
            2 * b - m := by
          have hcongr : (∑ q : Q, (if s q ≤ h0 then 0 else 2 * s q - d)) =
              ∑ q : Q, (2 * s q - d) := by
            apply Finset.sum_congr rfl
            intro q hq
            have hnot : ¬ s q ≤ h0 := by
              have hgt := hs_gt q
              omega
            simp [hnot]
          rw [hcongr]
          have hterm : ∀ q : Q, (2 * s q - d) + d = 2 * s q := by
            intro q
            have hgt : h0 < s q := hs_gt q
            omega
          have hsum_eq : (∑ q : Q, (2 * s q - d)) + c * d = 2 * b := by
            calc
              (∑ q : Q, (2 * s q - d)) + c * d
                  = (∑ q : Q, (2 * s q - d)) + ∑ q : Q, d := by
                      rw [Finset.sum_const, Finset.card_univ, hQcard, Nat.nsmul_eq_mul]
              _ = ∑ q : Q, ((2 * s q - d) + d) := by
                      rw [Finset.sum_add_distrib]
              _ = ∑ q : Q, 2 * s q := by
                      apply Finset.sum_congr rfl
                      intro q hq
                      exact hterm q
              _ = 2 * (∑ q : Q, s q) := by
                      rw [Finset.mul_sum]
              _ = 2 * b := by rw [hsum]
          have hm_le : m ≤ 2 * b := by omega
          symm
          rw [Nat.sub_eq_iff_eq_add hm_le]
          omega
        have hT_le : (S.filter (fun x => x + h ∈ S)).card ≤
            max (b - c * (d / 2)) (2 * b - m) := by
          rw [hS_T, hcost]
          exact le_max_right _ _
        exact ⟨S, hcard, le_antisymm hT_le hge⟩
  rcases hAttain with ⟨S, hS_card, hS_T⟩
  refine ⟨?_, ?_⟩
  · exact ⟨S, hS_card, hS_T.symm⟩
  · intro v hv
    rcases hv with ⟨S', hS'_card, hv⟩
    rw [hv]
    exact hLower S' hS'_card
