import Conjectures.ArxivProblems.TriangularMinusOne.GluedPlaneJordan

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.3 (Part 4b: Chordless cycle enclosure and planar interior edge bound e_i <= 3t - 6
from combinatorial Jordan separation) of the Erdos-Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section JordanSeparation

variable {D V : Type*}

/-! ### Part 3: `cycle_enclosure`, `three_cycle_facial`, and `common_nbr_enclosure` -/

set_option maxHeartbeats 800000 in
/-- General chordless `cycle_enclosure` for ANY simple `HomotopyDiskPlane G`!
Proves all 9 clauses of `SimplePlaneTri.cycle_enclosure` purely combinatorially from
`jordan_disk_of_cycle` (including our 12-line proof of `t ≥ 3 → e_i ≤ 3t - 6`!). -/
theorem cycle_enclosure_of_homotopy (G : HomotopyDiskPlane D V)
    (hno_loop : ∀ d : D, G.T.vert d ≠ G.T.head d)
    (hno_par : ∀ d₁ d₂ : D, G.T.vert d₁ = G.T.vert d₂ → G.T.head d₁ = G.T.head d₂ → d₁ = d₂)
    (C : List V) (hC3 : 3 ≤ C.length) (hCnod : C.Nodup)
    (hCadj : ∀ i : Fin C.length,
      G.toPlaneTri.adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    (hCchord : ∀ i j : Fin C.length,
      (i.val + 1) % C.length ≠ j.val → (j.val + 1) % C.length ≠ i.val →
      ¬ G.toPlaneTri.adj C[i] C[j]) :
    ∃ (intV : Finset V) (e_i : ℕ),
      Disjoint intV C.toFinset ∧
      (∀ u ∈ intV, ∀ w : V, G.toPlaneTri.adj u w → w ∈ intV ∨ w ∈ C.toFinset) ∧
      (∀ d : D, G.toPlaneTri.oppLeft d ∈ intV → G.toPlaneTri.oppRight d ∈ intV →
        (G.T.vert d ∈ intV ∨ G.T.head d ∈ intV) ∨
        (∃ i j : Fin C.length, C[i] = G.T.vert d ∧ C[j] = G.T.head d ∧
          (i.val + 1) % C.length ≠ j.val ∧ (j.val + 1) % C.length ≠ i.val)) ∧
      (∑ v ∈ intV, (G.deg v : ℤ) = 3 * (intV.card : ℤ) + (C.length : ℤ) - 3 + (e_i : ℤ)) ∧
      (intV.card = 0 → 4 ≤ C.length →
        ∃ i j : Fin C.length, G.toPlaneTri.adj C[i] C[j] ∧
          (i.val + 1) % C.length ≠ j.val ∧ (j.val + 1) % C.length ≠ i.val) ∧
      (intV.card = 1 → e_i = 0) ∧
      (intV.card = 2 → e_i ≤ 1 ∧ (e_i = 1 → ∃ u ∈ intV, ∃ w ∈ intV, u ≠ w ∧ G.toPlaneTri.adj u w)) ∧
      (3 ≤ intV.card → e_i ≤ 3 * intV.card - 6) ∧
      (intV.card = 1 → ∀ u ∈ intV, ∀ v ∈ C.toFinset, G.toPlaneTri.adj u v) ∧
      (intV.card = 0 → ∀ h3 : C.length = 3,
        G.toPlaneTri.boundsFace (C[0]'(by omega)) (C[1]'(by omega)) (C[2]'(by omega))) := by
  set T := G.T
  set m := C.length
  obtain ⟨DiskD, S_in, d_bd, Φ, s, _, hD_nf, hS_sub, hS_ne, _, _, _, hS_nf, _, _, _, _, _,
    hS_bd, hS_bd_card, hC_sub_V, hint_surr, hS_dual, hEuler⟩ :=
    jordan_disk_of_cycle G hno_loop hno_par C hC3 hCnod hCadj
  set VS := S_in.image T.vert
  set ES := S_in.image (fun d => s(d, T.twin d))
  set faceClasses := S_in.image (fun d => ({d, T.nextF d, T.prevF d} : Finset D))
  set B_in := S_in.filter (fun d => T.twin d ∉ S_in)
  change B_in.card = m at hS_bd_card
  set C_in := S_in.filter (fun d => T.twin d ∈ S_in)
  set intV := VS \ C.toFinset
  have hS_pf : ∀ d ∈ S_in, T.prevF d ∈ S_in := fun d hd => by unfold DartTri.prevF; exact hS_nf _ (hS_nf d hd)
  have hhead_VS : ∀ d ∈ S_in, T.head d ∈ VS := fun d hd => by
    unfold DartTri.head; rw [← T.vert_nextF]; exact Finset.mem_image_of_mem T.vert (hS_nf d hd)
  -- Undirected edges with both endpoints in `intV`:
  let E_i : Finset (Sym2 D) := ES.filter (fun e => ∃ d ∈ S_in, s(d, T.twin d) = e ∧ T.vert d ∈ intV ∧ T.head d ∈ intV)
  let E_c : Finset (Sym2 D) := ES.filter (fun e => ∃ d ∈ S_in, s(d, T.twin d) = e ∧
    ((T.vert d ∈ intV ∧ T.head d ∈ C.toFinset) ∨ (T.vert d ∈ C.toFinset ∧ T.head d ∈ intV)))
  let E_b : Finset (Sym2 D) := B_in.image (fun d => s(d, T.twin d))
  -- No chord of `C` can lie inside `S_in` (so EVERY edge of `ES` is in `E_b`, `E_c`, or `E_i`!):
  have hno_chord_S : ∀ d ∈ S_in, T.vert d ∈ C.toFinset → T.head d ∈ C.toFinset → d ∈ B_in := by
    intro d hd hv hh
    obtain ⟨i_nat, hi_lt, hvi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    obtain ⟨j_nat, hj_lt, hhj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hh)
    set i : Fin m := ⟨i_nat, hi_lt⟩; set j : Fin m := ⟨j_nat, hj_lt⟩
    have hadj : G.toPlaneTri.adj C[i] C[j] := ⟨d, hvi.symm, hhj.symm⟩
    have hconsec : (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
      by_contra hno; push Not at hno; exact hCchord i j hno.1 hno.2 hadj
    -- So `d` is on the cycle `C`, hence EITHER `d ∈ B_in` OR `T.twin d ∈ B_in`!
    -- Wait: can `T.twin d ∈ B_in` while `d ∈ S_in`? NO, because `T.twin d ∈ B_in` means `T.twin (T.twin d) = d ∉ S_in`!
    by_contra hnb
    have htw_in : T.twin d ∈ S_in := by
      by_contra hntw; exact hnb (Finset.mem_filter.mpr ⟨hd, hntw⟩)
    -- Wait: if BOTH `d ∈ S_in` and `T.twin d ∈ S_in`, then NEITHER `d` nor `T.twin d` is in `B_in`, contradicting that ONE of `ce k, twin (ce k)` IS in `B_in`!
    have hbd_ex : ∀ k : Fin m, ∃ x ∈ B_in,
        (T.vert x = C[k] ∧ T.head x = C[(k.val + 1) % m]'(Nat.mod_lt _ (by omega))) ∨
        (T.head x = C[k] ∧ T.vert x = C[(k.val + 1) % m]'(Nat.mod_lt _ (by omega))) := by
      -- Since `B_in.card = m` and every `x ∈ B_in` corresponds to some `k : Fin m` (injectively by `no_par`!), every `k` is hit!
      let idxOf (x : D) : Fin m :=
        if h : ∃ k : Fin m, (T.vert x = C[k] ∧ T.head x = C[(k.val + 1) % m]'(Nat.mod_lt _ (by omega))) ∨
            (T.head x = C[k] ∧ T.vert x = C[(k.val + 1) % m]'(Nat.mod_lt _ (by omega))) then h.choose else ⟨0, by omega⟩
      have hidx_inj : Set.InjOn idxOf B_in := by
        intro x hx y hy hxy
        have hx' := hS_bd x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
        have hy' := hS_bd y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
        dsimp only [idxOf] at hxy
        rw [dite_eq_left_of_eq_true (eq_true hx'), dite_eq_left_of_eq_true (eq_true hy')] at hxy
        have hxs := hx'.choose_spec; have hys := hy'.choose_spec
        rw [hxy] at hxs
        rcases hxs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hys with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hno_par x y (h1.trans h3.symm) (h2.trans h4.symm)
        · exfalso; have htw_eq := hno_par (T.twin x) y (h2.trans h4.symm)
            (by unfold DartTri.head; rw [T.twin_invol]; exact h1.trans h3.symm)
          exact (Finset.mem_filter.mp hx).2 (htw_eq ▸ (Finset.mem_filter.mp hy).1)
        · exfalso; have htw_eq := hno_par (T.twin x) y (h1.trans h3.symm)
            (by unfold DartTri.head; rw [T.twin_invol]; exact h2.trans h4.symm)
          exact (Finset.mem_filter.mp hx).2 (htw_eq ▸ (Finset.mem_filter.mp hy).1)
        · exact hno_par x y (h2.trans h4.symm) (h1.trans h3.symm)
      have hsurj : B_in.image idxOf = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_image_of_injOn hidx_inj, hS_bd_card, Finset.card_univ, Fintype.card_fin])
      intro k
      have hk_mem : k ∈ B_in.image idxOf := by rw [hsurj]; exact Finset.mem_univ k
      rcases Finset.mem_image.mp hk_mem with ⟨x, hx, hxk⟩
      have hx' := hS_bd x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      dsimp only [idxOf] at hxk; rw [dite_eq_left_of_eq_true (eq_true hx')] at hxk
      exact ⟨x, hx, hxk ▸ hx'.choose_spec⟩
    rcases hconsec with h1 | h2
    · obtain ⟨x, hxB, hxs⟩ := hbd_ex i
      rcases hxs with ⟨hv1, hh1⟩ | ⟨hh1, hv1⟩
      · have hdx : d = x := hno_par d x (hvi.symm.trans hv1.symm) (hhj.symm.trans (by simp only [h1] at hh1; exact hh1.symm))
        exact hnb (hdx ▸ hxB)
      · have hdx : T.twin d = x := hno_par (T.twin d) x (hhj.symm.trans (by simp only [h1] at hv1; exact hv1.symm))
          (by unfold DartTri.head; rw [T.twin_invol]; exact hvi.symm.trans hh1.symm)
        exact (Finset.mem_filter.mp hxB).2 (by rw [← hdx, T.twin_invol]; exact hd)
    · obtain ⟨x, hxB, hxs⟩ := hbd_ex j
      rcases hxs with ⟨hv1, hh1⟩ | ⟨hh1, hv1⟩
      · have hdx : T.twin d = x := hno_par (T.twin d) x (hhj.symm.trans hv1.symm)
          (by unfold DartTri.head; rw [T.twin_invol]; exact hvi.symm.trans (by simp only [h2] at hh1; exact hh1.symm))
        exact (Finset.mem_filter.mp hxB).2 (by rw [← hdx, T.twin_invol]; exact hd)
      · have hdx : d = x := hno_par d x (hvi.symm.trans (by simp only [h2] at hv1; exact hv1.symm)) (hhj.symm.trans hh1.symm)
        exact hnb (hdx ▸ hxB)
  -- Basic edge/face/vertex counts of `S_in`:
  have h3F : 3 * faceClasses.card = S_in.card := by
    have hfib : ∀ f ∈ faceClasses, (S_in.filter (fun d => ({d, T.nextF d, T.prevF d} : Finset D) = f)).card = 3 := by
      intro f hf; rcases Finset.mem_image.mp hf with ⟨d, hd, rfl⟩
      have hset : S_in.filter (fun x => ({x, T.nextF x, T.prevF x} : Finset D) = {d, T.nextF d, T.prevF d}) = {d, T.nextF d, T.prevF d} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, heq⟩; have : x ∈ ({d, T.nextF d, T.prevF d} : Finset D) := by rw [← heq]; simp
          simpa using this
        · rintro (rfl | rfl | rfl)
          · exact ⟨hd, rfl⟩
          · exact ⟨hS_nf d hd, faceSet_eq_nf T d⟩
          · exact ⟨hS_pf d hd, faceSet_eq_pf T d⟩
      rw [hset]
      have h12 : d ≠ T.nextF d := (T.nextF_ne d).symm
      have h13 : d ≠ T.prevF d := fun h => T.nextF_ne d (by have := congrArg T.nextF h; rwa [T.nextF_prevF] at this)
      have h23 : T.nextF d ≠ T.prevF d := (T.nextF_ne (T.nextF d)).symm
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hpart : ∑ f ∈ faceClasses, (S_in.filter (fun d => ({d, T.nextF d, T.prevF d} : Finset D) = f)).card = S_in.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hd => ⟨_, Finset.mem_image_of_mem _ hd, hd, rfl⟩⟩
      · intro f1 _ f2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2E : 2 * ES.card = S_in.card + m := by
    have hEb_card : E_b.card = m := by
      rw [← hS_bd_card]
      refine Finset.card_image_of_injOn fun d1 h1 d2 h2 heq => ?_
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd (h ▸ (Finset.mem_filter.mp h1).1) (Finset.mem_filter.mp h2).2
    have hEc_2 : 2 * (C_in.image (fun d => s(d, T.twin d))).card = C_in.card := by
      set EC := C_in.image (fun d => s(d, T.twin d))
      have hfib : ∀ e ∈ EC, (C_in.filter (fun d => s(d, T.twin d) = e)).card = 2 := by
        intro e he; rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
        have hset : C_in.filter (fun x => s(x, T.twin x) = s(d, T.twin d)) = {d, T.twin d} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; left; rfl; right; rfl
          · rintro (rfl | rfl); exact ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
            exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).2, by rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).1⟩,
              Or.inr ⟨rfl, T.twin_invol d⟩⟩
        rw [hset, Finset.card_pair (T.twin_ne d).symm]
      have hpart : ∑ e ∈ EC, (C_in.filter (fun d => s(d, T.twin d) = e)).card = C_in.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext d; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hd => ⟨_, Finset.mem_image_of_mem _ hd, hd, rfl⟩⟩
        · intro e1 _ e2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hES_u : ES = E_b ∪ C_in.image (fun d => s(d, T.twin d)) := by
      ext e; simp only [ES, E_b, B_in, C_in, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨d, hd, rfl⟩; by_cases htw : T.twin d ∈ S_in
        · exact Or.inr ⟨d, ⟨hd, htw⟩, rfl⟩
        · exact Or.inl ⟨d, ⟨hd, htw⟩, rfl⟩
      · rintro (⟨d, ⟨hd, _⟩, rfl⟩ | ⟨d, ⟨hd, _⟩, rfl⟩) <;> exact ⟨d, hd, rfl⟩
    have hES_d : Disjoint E_b (C_in.image (fun d => s(d, T.twin d))) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨d1, hd1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨d2, hd2, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).2
      · exact (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).1
    have hBC : B_in.card + C_in.card = S_in.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := S_in) (p := fun d => T.twin d ∈ S_in)
      change C_in.card + B_in.card = S_in.card at h1; omega
    rw [hES_u, Finset.card_union_of_disjoint hES_d]; omega
  -- Partition `ES = E_b ⊔ E_c ⊔ E_i` and handshaking on `intV`:
  have hV_split : VS.card = intV.card + m := by
    have h1 := Finset.card_sdiff (s := C.toFinset) (t := VS)
    rw [Finset.inter_eq_left.mpr hC_sub_V, List.toFinset_card_of_nodup hCnod] at h1
    change intV.card = VS.card - m at h1
    have hle : m ≤ VS.card := by change C.length ≤ VS.card; rw [← List.toFinset_card_of_nodup hCnod]; exact Finset.card_le_card hC_sub_V
    omega
  have hE_eq : ES.card = 3 * intV.card + 2 * m - 3 := by omega
  have hF_eq : faceClasses.card = 2 * intV.card + m - 2 := by omega
  have hE_part : ES.card = m + E_c.card + E_i.card := by
    have hEb_card : E_b.card = m := by
      rw [← hS_bd_card]
      refine Finset.card_image_of_injOn fun d1 h1 d2 h2 heq => ?_
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd (h ▸ (Finset.mem_filter.mp h1).1) (Finset.mem_filter.mp h2).2
    have hcov : ES = E_b ∪ (E_c ∪ E_i) := by
      ext e; simp only [Finset.mem_union, E_b, E_c, E_i, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro he; rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
        by_cases hv : T.vert d ∈ intV <;> by_cases hh : T.head d ∈ intV
        · exact Or.inr (Or.inr ⟨he, d, hd, rfl, hv, hh⟩)
        · have hhC : T.head d ∈ C.toFinset := by
            have := hhead_VS d hd; by_contra hnc; exact hh (Finset.mem_sdiff.mpr ⟨this, hnc⟩)
          exact Or.inr (Or.inl ⟨he, d, hd, rfl, Or.inl ⟨hv, hhC⟩⟩)
        · have hvC : T.vert d ∈ C.toFinset := by
            have := Finset.mem_image_of_mem T.vert hd; by_contra hnc; exact hv (Finset.mem_sdiff.mpr ⟨this, hnc⟩)
          exact Or.inr (Or.inl ⟨he, d, hd, rfl, Or.inr ⟨hvC, hh⟩⟩)
        · have hvC : T.vert d ∈ C.toFinset := by
            have := Finset.mem_image_of_mem T.vert hd; by_contra hnc; exact hv (Finset.mem_sdiff.mpr ⟨this, hnc⟩)
          have hhC : T.head d ∈ C.toFinset := by
            have := hhead_VS d hd; by_contra hnc; exact hh (Finset.mem_sdiff.mpr ⟨this, hnc⟩)
          exact Or.inl ⟨d, hno_chord_S d hd hvC hhC, rfl⟩
      · rintro (⟨d, hd, rfl⟩ | ⟨he, _⟩ | ⟨he, _⟩)
        · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hd).1
        · exact he
        · exact he
    have hdisj_bc : Disjoint E_b (E_c ∪ E_i) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨d1, hd1, rfl⟩
      obtain ⟨i, hi⟩ := hS_bd d1 (Finset.mem_filter.mp hd1).1 (Finset.mem_filter.mp hd1).2
      have h1C : T.vert d1 ∈ C.toFinset ∧ T.head d1 ∈ C.toFinset := by
        rcases hi with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact ⟨by change G.T.vert d1 ∈ C.toFinset; rw [h1']; exact List.mem_toFinset.mpr (List.getElem_mem _),
                 by change G.T.head d1 ∈ C.toFinset; rw [h2']; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
        · exact ⟨by change G.T.vert d1 ∈ C.toFinset; rw [h2']; exact List.mem_toFinset.mpr (List.getElem_mem _),
                 by change G.T.head d1 ∈ C.toFinset; rw [h1']; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hcheck : ∀ d2 ∈ S_in, s(d2, T.twin d2) = s(d1, T.twin d1) → T.vert d2 ∉ intV ∧ T.head d2 ∉ intV := by
        intro d2 _ heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 h1C.1, fun h => (Finset.mem_sdiff.mp h).2 h1C.2⟩
        · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 h1C.2,
            fun h => by
              have h' : T.vert d1 ∈ intV := by unfold DartTri.head at h; rwa [T.twin_invol] at h
              exact (Finset.mem_sdiff.mp h').2 h1C.1⟩
      rcases Finset.mem_union.mp h2 with hc | hi'
      · rcases (Finset.mem_filter.mp hc).2 with ⟨d2, hd2, heq, ⟨ha, _⟩ | ⟨_, hb⟩⟩
        · exact (hcheck d2 hd2 heq).1 ha
        · exact (hcheck d2 hd2 heq).2 hb
      · rcases (Finset.mem_filter.mp hi').2 with ⟨d2, hd2, heq, ha, _⟩
        exact (hcheck d2 hd2 heq).1 ha
    have hdisj_ci : Disjoint E_c E_i := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨d1, _, he1, hcase⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨d2, _, he2, hv2, hh2⟩
      have heq := he1.trans he2.symm; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases hcase with ⟨_, hC⟩ | ⟨hC, _⟩
        · exact (Finset.mem_sdiff.mp hh2).2 hC
        · exact (Finset.mem_sdiff.mp hv2).2 hC
      · rcases hcase with ⟨_, hC⟩ | ⟨hC, _⟩
        · exact (Finset.mem_sdiff.mp hv2).2 (by unfold DartTri.head at hC; rw [T.twin_invol] at hC; exact hC)
        · exact (Finset.mem_sdiff.mp hh2).2 hC
    rw [hcov, Finset.card_union_of_disjoint hdisj_bc, Finset.card_union_of_disjoint hdisj_ci, hEb_card]
    ring
  -- Handshaking on `intV`: `∑ v ∈ intV, deg v = 2 * E_i.card + E_c.card`!
  have hhand : ∑ v ∈ intV, G.deg v = 2 * E_i.card + E_c.card := by
    -- Darts out of `intV` equal `D_int := S_in.filter (fun d => T.vert d ∈ intV)`:
    let D_int := S_in.filter (fun d => T.vert d ∈ intV)
    have hsum_deg : ∑ v ∈ intV, G.deg v = D_int.card := by
      have hbi : D_int = intV.biUnion (fun v => D_int.filter (fun d => T.vert d = v)) := by
        ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, D_int]
        exact ⟨fun ⟨hd, hv⟩ => ⟨T.vert d, hv, ⟨hd, hv⟩, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      have hdisj : (intV : Set V).PairwiseDisjoint (fun v => D_int.filter (fun d => T.vert d = v)) := by
        intro u _ v _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨d₀, hd₀⟩ := G.exists_dart v
      have horb : D_int.filter (fun d => T.vert d = v) =
          Finset.univ.image (fun j : Fin (G.deg v) => T.rotV^[j.val] d₀) := by
        ext d; simp only [D_int, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hdv⟩
          obtain ⟨k, hkl, hk⟩ := G.rotV_trans d₀ d (hd₀.trans hdv.symm)
          rw [hd₀] at hkl; exact ⟨⟨k, hkl⟩, hk⟩
        · rintro ⟨j, rfl⟩
          have hvt : ∀ n : ℕ, T.vert (T.rotV^[n] d₀) = v := fun n => by
            induction n with | zero => exact hd₀ | succ n ih => rw [Function.iterate_succ_apply', T.vert_rotV, ih]
          exact ⟨⟨(hint_surr v hv _ (hvt j.val)).1, by rw [hvt j.val]; exact hv⟩, hvt j.val⟩
      rw [horb, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b hab
      exact Fin.ext (cycle_orbit_inj T.rotV d₀ (G.deg v) (hd₀ ▸ G.rotV_pow_deg d₀)
        (fun k hk0 hkl => G.rotV_inj_lt d₀ k hk0 (hd₀.symm ▸ hkl)) a.isLt b.isLt hab)
    -- Split `D_int` into `D_ii` (`head ∈ intV`, size `2 * E_i.card`) and `D_ic` (`head ∈ C`, size `E_c.card`):
    let D_ii := D_int.filter (fun d => T.head d ∈ intV)
    let D_ic := D_int.filter (fun d => T.head d ∉ intV)
    have hD_split : D_ii.card + D_ic.card = D_int.card :=
      Finset.card_filter_add_card_filter_not _
    have hDii_card : D_ii.card = 2 * E_i.card := by
      have hbi : D_ii = E_i.biUnion (fun e => D_ii.filter (fun d => s(d, T.twin d) = e)) := by
        ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, D_ii, D_int, E_i, ES, Finset.mem_image]
        constructor
        · rintro ⟨⟨hd, hv⟩, hh⟩; exact ⟨s(d, T.twin d), ⟨⟨d, hd, rfl⟩, d, hd, rfl, hv, hh⟩, ⟨⟨hd, hv⟩, hh⟩, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      have hdisj : (E_i : Set (Sym2 D)).PairwiseDisjoint (fun e => D_ii.filter (fun d => s(d, T.twin d) = e)) := by
        intro e1 _ e2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbi, Finset.card_biUnion hdisj]
      have h2 : ∀ e ∈ E_i, (D_ii.filter (fun d => s(d, T.twin d) = e)).card = 2 := by
        intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨d, hd, rfl, hv, hh⟩
        have htw_in : T.twin d ∈ S_in := (hint_surr _ hv d rfl).2
        have hset : D_ii.filter (fun x => s(x, T.twin x) = s(d, T.twin d)) = {d, T.twin d} := by
          ext x; simp only [Finset.mem_filter, D_ii, D_int, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; left; rfl; right; rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨⟨hd, hv⟩, hh⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨htw_in, hh⟩, by unfold DartTri.head; rw [T.twin_invol]; exact hv⟩, Or.inr ⟨rfl, T.twin_invol d⟩⟩
        rw [hset, Finset.card_pair (T.twin_ne d).symm]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hDic_card : D_ic.card = E_c.card := by
      refine Finset.card_bij (fun d _ => s(d, T.twin d)) ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd1, hh⟩
        rcases Finset.mem_filter.mp hd1 with ⟨hdS, hv⟩
        have hhC : T.head d ∈ C.toFinset := by
          have := hhead_VS d hdS; by_contra hnc; exact hh (Finset.mem_sdiff.mpr ⟨this, hnc⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hdS, d, hdS, rfl, Or.inl ⟨hv, hhC⟩⟩
      · intro d1 h1 d2 h2 heq
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exfalso
          have h' : T.head d2 = T.vert d1 := by unfold DartTri.head; rw [← h]
          exact (Finset.mem_filter.mp h2).2 (by rw [h']; exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2)
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨d, hdS, rfl, ⟨hv, hhC⟩ | ⟨hvC, hh⟩⟩
        · exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdS, hv⟩, fun h => (Finset.mem_sdiff.mp h).2 hhC⟩, rfl⟩
        · have htwS : T.twin d ∈ S_in := (hint_surr _ hh (T.twin d) rfl).1
          exact ⟨T.twin d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htwS, hh⟩,
            fun h => by
              have h' : T.vert d ∈ intV := by unfold DartTri.head at h; rwa [T.twin_invol] at h
              exact (Finset.mem_sdiff.mp h').2 hvC⟩,
            by rw [T.twin_invol, Sym2.eq_swap]⟩
    omega
  -- Now prove our 12-line theorem `3 ≤ intV.card → E_i.card ≤ 3 * intV.card - 6` via face types `F_B, F_M, F_I`!
  have hEi_plan : 3 ≤ intV.card → E_i.card ≤ 3 * intV.card - 6 := by
    intro ht3
    -- Classify faces `f ∈ faceClasses` by `#(vertices of f in intV)`:
    let F_I := faceClasses.filter (fun f => ∀ d ∈ f, T.vert d ∈ intV)
    let F_M := faceClasses.filter (fun f => (f.filter (fun d => T.vert d ∈ intV)).card = 2)
    let F_B := faceClasses.filter (fun f => (f.filter (fun d => T.vert d ∈ intV)).card = 1)
    -- Every face `f ∈ faceClasses` has 1, 2, or 3 vertices in `intV` (cannot have 0 since `C` is chordless ⇒ no 3-vertex-on-C face unless `m = 3` and `t = 0`, impossible for `t ≥ 3`!):
    have hface_type : ∀ f ∈ faceClasses, f ∈ F_B ∨ f ∈ F_M ∨ f ∈ F_I := by
      intro f hf; rcases Finset.mem_image.mp hf with ⟨d, hd, rfl⟩
      set fset : Finset D := {d, T.nextF d, T.prevF d}
      have h12 : d ≠ T.nextF d := (T.nextF_ne d).symm
      have h13 : d ≠ T.prevF d := fun h => T.nextF_ne d (by have := congrArg T.nextF h; rwa [T.nextF_prevF] at this)
      have h23 : T.nextF d ≠ T.prevF d := (T.nextF_ne (T.nextF d)).symm
      have hcard3 : fset.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      by_cases h3 : ∀ x ∈ fset, T.vert x ∈ intV
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hf, h3⟩))
      · have hlt3 : (fset.filter (fun x => T.vert x ∈ intV)).card < 3 := by
          rw [← hcard3]; exact Finset.card_lt_card (Finset.filter_ssubset.mpr (by push Not at h3; exact h3))
        have hpos : 0 < (fset.filter (fun x => T.vert x ∈ intV)).card := by
          by_contra h0; have hnone : ∀ x ∈ fset, T.vert x ∉ intV := by
            intro x hx hxi; exact h0 (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩)
          -- All 3 darts of `fset` have both endpoints in `C.toFinset`, so all 3 are in `B_in`!
          have hall_B : ∀ x ∈ fset, x ∈ B_in := fun x hx => by
            have hxS : x ∈ S_in := by
              simp only [fset, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl; exact hd; exact hS_nf d hd; exact hS_pf d hd
            have hxv : T.vert x ∈ C.toFinset := by
              have := Finset.mem_image_of_mem T.vert hxS; by_contra hc; exact hnone x hx (Finset.mem_sdiff.mpr ⟨this, hc⟩)
            have hxh : T.head x ∈ C.toFinset := by
              have hnf_in : T.nextF x ∈ fset := by
                simp only [fset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl | rfl; right; left; rfl; right; right; rfl; left; exact T.nextF_prevF d
              have hvs := hhead_VS x hxS; by_contra hc; exact hnone (T.nextF x) hnf_in
                (Finset.mem_sdiff.mpr ⟨by rwa [T.vert_nextF], by rw [T.vert_nextF]; exact hc⟩)
            exact hno_chord_S x hxS hxv hxh
          -- Then `fset` is a closed dual component of `S_in`, so by `hS_dual`, `S_in = fset`, hence `VS.card ≤ 3`, contradicting `t ≥ 3`!
          have hS_eq_f : S_in ⊆ fset := by
            intro y hy; obtain ⟨w, hvw, hwy⟩ := hS_dual d hd y hy
            have hstay : ∀ (x : D) (wl : List DartStep), x ∈ fset → DualWalkValid T S_in C_in x wl → walkDart T x wl ∈ fset := by
              intro x wl; induction wl generalizing x with
              | nil => exact fun hx _ => hx
              | cons st ss ih => intro hx hv; cases st with
                | nextF => simp only [walkDart, stepDart]; exact ih _ (by simp only [fset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl; right; left; rfl; right; right; rfl; left; exact T.nextF_prevF d) hv.2
                | prevF => simp only [walkDart, stepDart]; exact ih _ (by simp only [fset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl; right; right; rfl; left; exact T.prevF_nextF d; right; left; unfold DartTri.prevF; rw [T.nextF_cube]) hv.2
                | twin => exact absurd (Finset.mem_filter.mp hv.1).2 (Finset.mem_filter.mp (hall_B x hx)).2
            exact hwy ▸ hstay d w (by simp [fset]) hvw
          have hcard_le : VS.card ≤ 3 := (Finset.card_image_le).trans ((Finset.card_le_card hS_eq_f).trans (le_of_eq hcard3))
          omega
        rcases (by omega : (fset.filter (fun x => T.vert x ∈ intV)).card = 1 ∨ (fset.filter (fun x => T.vert x ∈ intV)).card = 2) with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨hf, h1⟩)
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hf, h2⟩))
    -- Disjointness & partition `faceClasses.card = F_B.card + F_M.card + F_I.card`:
    have hFI_card3 : ∀ f ∈ F_I, (f.filter (fun x => T.vert x ∈ intV)).card = 3 := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfs, hall⟩
      rcases Finset.mem_image.mp hfs with ⟨d, _, rfl⟩
      have h12 : d ≠ T.nextF d := (T.nextF_ne d).symm
      have h13 : d ≠ T.prevF d := fun h => T.nextF_ne d (by have := congrArg T.nextF h; rwa [T.nextF_prevF] at this)
      have h23 : T.nextF d ≠ T.prevF d := (T.nextF_ne (T.nextF d)).symm
      rw [Finset.filter_eq_self.mpr hall, Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hdisj_BM : Disjoint F_B F_M := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hdisj_BMI : Disjoint (F_B ∪ F_M) F_I := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have c3 := hFI_card3 f h2
      rcases Finset.mem_union.mp h1 with h | h <;> have c := (Finset.mem_filter.mp h).2 <;> omega
    have hFS_u : faceClasses = (F_B ∪ F_M) ∪ F_I := by
      ext f; simp only [Finset.mem_union]
      constructor
      · intro hf; rcases hface_type f hf with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h
      · rintro ((h | h) | h) <;> exact (Finset.mem_filter.mp h).1
    have hFS_split : faceClasses.card = F_B.card + F_M.card + F_I.card := by
      rw [hFS_u, Finset.card_union_of_disjoint hdisj_BMI, Finset.card_union_of_disjoint hdisj_BM]
    -- Bijection `B_in → F_B` via `d ↦ {d, nextF d, prevF d}`:
    have hFB_card : F_B.card = m := by
      rw [← hS_bd_card]
      symm
      refine Finset.card_bij (fun d _ => ({d, T.nextF d, T.prevF d} : Finset D)) ?_ ?_ ?_
      · intro d hd
        have hdS : d ∈ S_in := (Finset.mem_filter.mp hd).1
        obtain ⟨i, hi⟩ := hS_bd d hdS (Finset.mem_filter.mp hd).2
        have hvC : T.vert d ∈ C.toFinset := by
          rcases hi with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [h1]; rw [h2]] <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
        have hhC : T.head d ∈ C.toFinset := by
          rcases hi with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [h2]; rw [h1]] <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
        have hnv1 : T.vert d ∉ intV := fun h => (Finset.mem_sdiff.mp h).2 hvC
        have hnv2 : T.vert (T.nextF d) ∉ intV := by rw [T.vert_nextF]; exact fun h => (Finset.mem_sdiff.mp h).2 hhC
        have hfs : ({d, T.nextF d, T.prevF d} : Finset D) ∈ faceClasses := Finset.mem_image_of_mem _ hdS
        rcases hface_type _ hfs with hB | hM | hI
        · exact hB
        · exfalso
          have hsub : ({d, T.nextF d, T.prevF d} : Finset D).filter (fun x => T.vert x ∈ intV) ⊆ {T.prevF d} := by
            intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxm, hxv⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxm ⊢
            rcases hxm with rfl | rfl | rfl; exact absurd hxv hnv1; exact absurd hxv hnv2; rfl
          have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle
          have := (Finset.mem_filter.mp hM).2; omega
        · exfalso; exact hnv1 ((Finset.mem_filter.mp hI).2 d (by simp))
      · intro d1 hd1 d2 hd2 heq
        have hd1S := (Finset.mem_filter.mp hd1).1; have hd2S := (Finset.mem_filter.mp hd2).1
        obtain ⟨i1, hi1⟩ := hS_bd d1 hd1S (Finset.mem_filter.mp hd1).2
        obtain ⟨i2, hi2⟩ := hS_bd d2 hd2S (Finset.mem_filter.mp hd2).2
        have hnv1 : T.vert d1 ∉ intV := fun h => (Finset.mem_sdiff.mp h).2 (by
          change G.T.vert d1 ∈ C.toFinset
          rcases hi1 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [h1]; rw [h2]] <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
        have hnv2 : T.vert (T.nextF d1) ∉ intV := by
          rw [T.vert_nextF]; exact fun h => (Finset.mem_sdiff.mp h).2 (by
            change G.T.head d1 ∈ C.toFinset
            rcases hi1 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [h2]; rw [h1]] <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
        have hnv_d2 : T.vert d2 ∉ intV := fun h => (Finset.mem_sdiff.mp h).2 (by
          change G.T.vert d2 ∈ C.toFinset
          rcases hi2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [h1]; rw [h2]] <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
        have hnh_d2 : T.vert (T.nextF d2) ∉ intV := by
          rw [T.vert_nextF]; exact fun h => (Finset.mem_sdiff.mp h).2 (by
            change G.T.head d2 ∈ C.toFinset
            rcases hi2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [h2]; rw [h1]] <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
        have hpf_in : T.vert (T.prevF d1) ∈ intV := by
          have hfs : ({d1, T.nextF d1, T.prevF d1} : Finset D) ∈ faceClasses := Finset.mem_image_of_mem _ hd1S
          rcases hface_type _ hfs with hB | hM | hI
          · by_contra hnp
            have hemp : ({d1, T.nextF d1, T.prevF d1} : Finset D).filter (fun x => T.vert x ∈ intV) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | rfl | rfl); exact hnv1; exact hnv2; exact hnp
            have := (Finset.mem_filter.mp hB).2; rw [hemp, Finset.card_empty] at this; omega
          · by_contra hnp
            have hemp : ({d1, T.nextF d1, T.prevF d1} : Finset D).filter (fun x => T.vert x ∈ intV) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | rfl | rfl); exact hnv1; exact hnv2; exact hnp
            have := (Finset.mem_filter.mp hM).2; rw [hemp, Finset.card_empty] at this; omega
          · exact (Finset.mem_filter.mp hI).2 (T.prevF d1) (by simp)
        have hd2_mem : d2 ∈ ({d1, T.nextF d1, T.prevF d1} : Finset D) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd2_mem
        rcases hd2_mem with rfl | rfl | rfl
        · rfl
        · exfalso; exact hnh_d2 (by change T.vert (T.prevF d1) ∈ intV; exact hpf_in)
        · exact absurd hpf_in hnv_d2
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfs, hcard1⟩
        rcases Finset.mem_image.mp hfs with ⟨d, hdS, rfl⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (({d, T.nextF d, T.prevF d} : Finset D).filter (fun z => T.vert z ∈ intV)).card)
        rcases Finset.mem_filter.mp hx with ⟨hxm, hxv⟩
        have hfeq : ({x, T.nextF x, T.prevF x} : Finset D) = {d, T.nextF d, T.prevF d} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
          rcases hxm with rfl | rfl | rfl; rfl; exact faceSet_eq_nf T d; exact faceSet_eq_pf T d
        have hxS : x ∈ S_in := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
          rcases hxm with rfl | rfl | rfl; exact hdS; exact hS_nf d hdS; exact hS_pf d hdS
        have huniq : ∀ y ∈ ({x, T.nextF x, T.prevF x} : Finset D), T.vert y ∈ intV → y = x := by
          intro y hy hyv
          have hsub : {x, y} ⊆ ({d, T.nextF d, T.prevF d} : Finset D).filter (fun z => T.vert z ∈ intV) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hx; exact Finset.mem_filter.mpr ⟨hfeq ▸ hy, hyv⟩
          by_contra hne
          have h2 : 2 ≤ (({d, T.nextF d, T.prevF d} : Finset D).filter (fun z => T.vert z ∈ intV)).card := by
            calc 2 = ({x, y} : Finset D).card := (Finset.card_pair (Ne.symm hne)).symm
              _ ≤ _ := Finset.card_le_card hsub
          omega
        have hnx_n : T.vert (T.nextF x) ∉ intV := fun h => (T.nextF_ne x) (huniq _ (by simp) h)
        have hpx_n : T.vert (T.prevF x) ∉ intV := fun h => by
          have h' := congrArg T.nextF (huniq _ (by simp) h); rw [T.nextF_prevF] at h'; exact (T.nextF_ne x) h'.symm
        have hnxS : T.nextF x ∈ S_in := hS_nf x hxS
        have hnx_vC : T.vert (T.nextF x) ∈ C.toFinset := by
          have := Finset.mem_image_of_mem T.vert hnxS; by_contra hc; exact hnx_n (Finset.mem_sdiff.mpr ⟨this, hc⟩)
        have hnx_hC : T.head (T.nextF x) ∈ C.toFinset := by
          have hvs := hhead_VS _ hnxS; by_contra hc
          have hvs' : T.vert (T.prevF x) ∈ VS := by unfold DartTri.prevF; rw [T.vert_nextF]; exact hvs
          have hc' : T.vert (T.prevF x) ∉ C.toFinset := by unfold DartTri.prevF; rw [T.vert_nextF]; exact hc
          exact hpx_n (Finset.mem_sdiff.mpr ⟨hvs', hc'⟩)
        exact ⟨T.nextF x, hno_chord_S _ hnxS hnx_vC hnx_hC, (faceSet_eq_nf T x).trans hfeq⟩
    -- Bijection `D_ic → F_B ∪ F_M` via `d ↦ {d, nextF d, prevF d}` gives `E_c.card = m + F_M.card`:
    let D_ic := (S_in.filter (fun d => T.vert d ∈ intV)).filter (fun d => T.head d ∉ intV)
    have hDic_eq_Ec : D_ic.card = E_c.card := by
      refine Finset.card_bij (fun d _ => s(d, T.twin d)) ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd1, hh⟩
        rcases Finset.mem_filter.mp hd1 with ⟨hdS, hv⟩
        have hhC : T.head d ∈ C.toFinset := by
          have := hhead_VS d hdS; by_contra hnc; exact hh (Finset.mem_sdiff.mpr ⟨this, hnc⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hdS, d, hdS, rfl, Or.inl ⟨hv, hhC⟩⟩
      · intro d1 h1 d2 h2 heq
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exfalso
          have h' : T.head d2 = T.vert d1 := by unfold DartTri.head; rw [← h]
          exact (Finset.mem_filter.mp h2).2 (by rw [h']; exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2)
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨d, hdS, rfl, ⟨hv, hhC⟩ | ⟨hvC, hh⟩⟩
        · exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdS, hv⟩, fun h => (Finset.mem_sdiff.mp h).2 hhC⟩, rfl⟩
        · have htwS : T.twin d ∈ S_in := (hint_surr _ hh (T.twin d) rfl).1
          exact ⟨T.twin d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htwS, hh⟩,
            fun h => by
              have h' : T.vert d ∈ intV := by unfold DartTri.head at h; rwa [T.twin_invol] at h
              exact (Finset.mem_sdiff.mp h').2 hvC⟩,
            by rw [T.twin_invol, Sym2.eq_swap]⟩
    have hDic_card_BM : D_ic.card = (F_B ∪ F_M).card := by
      refine Finset.card_bij (fun d _ => ({d, T.nextF d, T.prevF d} : Finset D)) ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd1, hh⟩
        rcases Finset.mem_filter.mp hd1 with ⟨hdS, _⟩
        have hfs : ({d, T.nextF d, T.prevF d} : Finset D) ∈ faceClasses := Finset.mem_image_of_mem _ hdS
        rcases hface_type _ hfs with hB | hM | hI
        · exact Finset.mem_union_left _ hB
        · exact Finset.mem_union_right _ hM
        · exfalso; exact hh (by unfold DartTri.head; rw [← T.vert_nextF]; exact (Finset.mem_filter.mp hI).2 (T.nextF d) (by simp))
      · intro d1 h1 d2 h2 heq
        rcases Finset.mem_filter.mp h1 with ⟨h1', hh1⟩; have hv1 := (Finset.mem_filter.mp h1').2
        rcases Finset.mem_filter.mp h2 with ⟨h2', hh2⟩; have hv2 := (Finset.mem_filter.mp h2').2
        have hd2_mem : d2 ∈ ({d1, T.nextF d1, T.prevF d1} : Finset D) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd2_mem
        rcases hd2_mem with rfl | rfl | rfl
        · rfl
        · exfalso; rw [T.vert_nextF] at hv2; exact hh1 hv2
        · exfalso; exact hh2 (by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hv1)
      · intro f hf
        have hfs : f ∈ faceClasses := by rcases Finset.mem_union.mp hf with h | h <;> exact (Finset.mem_filter.mp h).1
        rcases Finset.mem_image.mp hfs with ⟨d, hdS, rfl⟩
        have hnot_all : ¬ ∀ x ∈ ({d, T.nextF d, T.prevF d} : Finset D), T.vert x ∈ intV := fun hall =>
          Finset.disjoint_left.mp hdisj_BMI hf (Finset.mem_filter.mpr ⟨hfs, hall⟩)
        have hsome : ∃ x ∈ ({d, T.nextF d, T.prevF d} : Finset D), T.vert x ∈ intV := by
          have hpos : 0 < (({d, T.nextF d, T.prevF d} : Finset D).filter (fun z => T.vert z ∈ intV)).card := by
            rcases Finset.mem_union.mp hf with h | h <;> have hc := (Finset.mem_filter.mp h).2 <;> omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos; exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
        by_cases h0 : T.vert d ∈ intV <;> by_cases h1 : T.vert (T.nextF d) ∈ intV <;> by_cases h2 : T.vert (T.prevF d) ∈ intV
        · exfalso; apply hnot_all; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl; exact h0; exact h1; exact h2
        · refine ⟨T.nextF d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS_nf d hdS, h1⟩, ?_⟩, faceSet_eq_nf T d⟩
          unfold DartTri.head; rw [← T.vert_nextF]; exact h2
        · refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdS, h0⟩, ?_⟩, rfl⟩
          unfold DartTri.head; rw [← T.vert_nextF]; exact h1
        · refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdS, h0⟩, ?_⟩, rfl⟩
          unfold DartTri.head; rw [← T.vert_nextF]; exact h1
        · refine ⟨T.prevF d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS_pf d hdS, h2⟩, ?_⟩, faceSet_eq_pf T d⟩
          unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact h0
        · refine ⟨T.nextF d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS_nf d hdS, h1⟩, ?_⟩, faceSet_eq_nf T d⟩
          unfold DartTri.head; rw [← T.vert_nextF]; exact h2
        · refine ⟨T.prevF d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS_pf d hdS, h2⟩, ?_⟩, faceSet_eq_pf T d⟩
          unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact h0
        · exfalso; rcases hsome with ⟨x, hxm, hxv⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
          rcases hxm with rfl | rfl | rfl; exact h0 hxv; exact h1 hxv; exact h2 hxv
    have hEc_eq : E_c.card = m + F_M.card := by
      rw [← hDic_eq_Ec, hDic_card_BM, Finset.card_union_of_disjoint hdisj_BM, hFB_card]
    -- Hence `E_i.card + F_M.card = 3 * intV.card - 3`, so it suffices to prove `3 ≤ F_M.card`!
    have hFM_ge3 : 3 ≤ F_M.card := by
      by_cases hFI_e : F_I = ∅
      · rw [hFI_e, Finset.card_empty, hFB_card] at hFS_split; omega
      · -- `F_I` is nonempty: let `D_I` be darts of `F_I` faces and `B_I = ∂D_I`!
        obtain ⟨f0, hf0⟩ := Finset.nonempty_iff_ne_empty.mpr hFI_e
        rcases Finset.mem_filter.mp hf0 with ⟨hf0S, hf0_all⟩
        rcases Finset.mem_image.mp hf0S with ⟨d0, hd0S, hf0_eq⟩
        let D_I := S_in.filter (fun d => T.vert d ∈ intV ∧ T.head d ∈ intV ∧ T.vert (T.prevF d) ∈ intV)
        have hDI_nf : ∀ d ∈ D_I, T.nextF d ∈ D_I := fun d hd => by
          rcases Finset.mem_filter.mp hd with ⟨hdS, h1, h2, h3⟩
          refine Finset.mem_filter.mpr ⟨hS_nf d hdS, ?_, ?_, ?_⟩
          · rw [T.vert_nextF]; exact h2
          · unfold DartTri.head; rw [← T.vert_nextF]; exact h3
          · rw [T.prevF_nextF]; exact h1
        have hDI_pf : ∀ d ∈ D_I, T.prevF d ∈ D_I := fun d hd => by unfold DartTri.prevF; exact hDI_nf _ (hDI_nf d hd)
        have hd0_DI : d0 ∈ D_I := by
          refine Finset.mem_filter.mpr ⟨hd0S, ?_, ?_, ?_⟩
          · exact hf0_all d0 (by rw [← hf0_eq]; simp)
          · unfold DartTri.head; rw [← T.vert_nextF]; exact hf0_all (T.nextF d0) (by rw [← hf0_eq]; simp)
          · exact hf0_all (T.prevF d0) (by rw [← hf0_eq]; simp)
        let B_I := D_I.filter (fun d => T.twin d ∉ D_I)
        let C_I := D_I.filter (fun d => T.twin d ∈ D_I)
        -- Injection `B_I ↪ F_M` via `d ↦ face(T.twin d)`:
        have hBI_le_FM : B_I.card ≤ F_M.card := by
          refine Finset.card_le_card_of_injOn (fun d => ({T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)} : Finset D)) ?_ ?_
          · intro d hd
            rcases Finset.mem_filter.mp hd with ⟨hdDI, hntw⟩
            rcases Finset.mem_filter.mp hdDI with ⟨_, hv, hh, _⟩
            have htwS : T.twin d ∈ S_in := (hint_surr _ hv d rfl).2
            have htw_v : T.vert (T.twin d) ∈ intV := hh
            have htw_h : T.vert (T.nextF (T.twin d)) ∈ intV := by
              rw [T.vert_nextF, T.twin_invol]; exact hv
            have htw_p : T.vert (T.prevF (T.twin d)) ∉ intV := fun hp =>
              hntw (Finset.mem_filter.mpr ⟨htwS, htw_v, by unfold DartTri.head; rw [← T.vert_nextF]; exact htw_h, hp⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ htwS, ?_⟩
            have hset : ({T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)} : Finset D).filter (fun x => T.vert x ∈ intV) =
                {T.twin d, T.nextF (T.twin d)} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hxv⟩; left; rfl; right; rfl; exact absurd hxv htw_p
              · rintro (rfl | rfl); exact ⟨Or.inl rfl, htw_v⟩; exact ⟨Or.inr (Or.inl rfl), htw_h⟩
            rw [hset, Finset.card_pair (T.nextF_ne (T.twin d)).symm]
          · intro d1 h1 d2 h2 heq
            rcases Finset.mem_filter.mp h1 with ⟨hd1, hntw1⟩
            rcases Finset.mem_filter.mp hd1 with ⟨_, hv1, hh1, _⟩
            rcases Finset.mem_filter.mp h2 with ⟨hd2, hntw2⟩
            rcases Finset.mem_filter.mp hd2 with ⟨_, hv2, hh2, _⟩
            have htw1S : T.twin d1 ∈ S_in := (hint_surr _ hv1 d1 rfl).2
            have htw1_p : T.vert (T.prevF (T.twin d1)) ∉ intV := fun hp =>
              hntw1 (Finset.mem_filter.mpr ⟨htw1S, hh1, by unfold DartTri.head; rw [T.twin_invol]; exact hv1, hp⟩)
            dsimp only at heq
            have hmem : T.twin d2 ∈ ({T.twin d1, T.nextF (T.twin d1), T.prevF (T.twin d1)} : Finset D) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · have h' := congrArg T.twin h; rw [T.twin_invol, T.twin_invol] at h'; exact h'.symm
            · exfalso
              have hhd2 : T.head (T.twin d2) ∈ intV := by unfold DartTri.head; rw [T.twin_invol]; exact hv2
              rw [h] at hhd2; unfold DartTri.head at hhd2; rw [← T.vert_nextF] at hhd2; exact htw1_p hhd2
            · exfalso; unfold DartTri.head at hh2; rw [h] at hh2; exact htw1_p hh2
        -- `B_I.Nonempty` (walk in `S_in` from `d0 ∈ D_I` to any `db ∈ B_in`!):
        have hBI_ne : B_I.Nonempty := by
          obtain ⟨db, hdb⟩ := Finset.card_pos.mp (by omega : 0 < B_in.card)
          have hdb_nDI : db ∉ D_I := fun hm => by
            obtain ⟨i, hi⟩ := hS_bd db (Finset.mem_filter.mp hdb).1 (Finset.mem_filter.mp hdb).2
            have hvC : T.vert db ∈ C.toFinset := by
              rcases hi with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [h1]; rw [h2]] <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).2.1).2 hvC
          obtain ⟨w, hvw, hweq⟩ := hS_dual d0 hd0S db (Finset.mem_filter.mp hdb).1
          have hexit : ∀ (x : D) (wl : List DartStep), x ∈ D_I → DualWalkValid T S_in C_in x wl → walkDart T x wl ∉ D_I → B_I.Nonempty := by
            intro x wl; induction wl generalizing x with
            | nil => intro hx _ hno; exact absurd hx hno
            | cons st ss ih =>
              intro hx hv hno; cases st with
              | nextF => exact ih _ (hDI_nf x hx) hv.2 hno
              | prevF => exact ih _ (hDI_pf x hx) hv.2 hno
              | twin =>
                by_cases htw : T.twin x ∈ D_I
                · exact ih _ htw hv.2 hno
                · exact ⟨x, Finset.mem_filter.mpr ⟨hx, htw⟩⟩
          exact hexit d0 w hd0_DI hvw (hweq.symm ▸ hdb_nDI)
        -- Balance at every vertex `v`: `(B_I.filter (head = v)).card = (B_I.filter (vert = v)).card`!
        have hbal : ∀ v : V, (B_I.filter (fun d => T.head d = v)).card = (B_I.filter (fun d => T.vert d = v)).card := fun v => by
          have hDI_bal : (D_I.filter (fun d => T.head d = v)).card = (D_I.filter (fun d => T.vert d = v)).card :=
            Finset.card_bij (fun d _ => T.nextF d)
              (fun d hd => Finset.mem_filter.mpr ⟨hDI_nf d (Finset.mem_filter.mp hd).1, by rw [T.vert_nextF]; exact (Finset.mem_filter.mp hd).2⟩)
              (fun a _ b _ h => by have := congrArg (fun x => T.nextF (T.nextF x)) h; rwa [T.nextF_cube, T.nextF_cube] at this)
              (fun d hd => ⟨T.prevF d, Finset.mem_filter.mpr ⟨hDI_pf d (Finset.mem_filter.mp hd).1, by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact (Finset.mem_filter.mp hd).2⟩, T.nextF_prevF d⟩)
          have hCI_tw : ∀ d ∈ C_I, T.twin d ∈ C_I := fun d hd =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).2, by rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).1⟩
          have hCI_bal : (C_I.filter (fun d => T.head d = v)).card = (C_I.filter (fun d => T.vert d = v)).card :=
            Finset.card_bij (fun d _ => T.twin d)
              (fun d hd => Finset.mem_filter.mpr ⟨hCI_tw d (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩)
              (fun a _ b _ h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
              (fun d hd => ⟨T.twin d, Finset.mem_filter.mpr ⟨hCI_tw d (Finset.mem_filter.mp hd).1, by unfold DartTri.head; rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).2⟩, T.twin_invol d⟩)
          have hsplit_h : (C_I.filter (fun d => T.head d = v)).card + (B_I.filter (fun d => T.head d = v)).card =
              (D_I.filter (fun d => T.head d = v)).card := by
            have h1 : C_I.filter (fun d => T.head d = v) = (D_I.filter (fun d => T.head d = v)).filter (fun d => T.twin d ∈ D_I) := by
              ext d; simp [C_I]; tauto
            have h2 : B_I.filter (fun d => T.head d = v) = (D_I.filter (fun d => T.head d = v)).filter (fun d => T.twin d ∉ D_I) := by
              ext d; simp [B_I]; tauto
            rw [h1, h2]; exact Finset.card_filter_add_card_filter_not _
          have hsplit_v : (C_I.filter (fun d => T.vert d = v)).card + (B_I.filter (fun d => T.vert d = v)).card =
              (D_I.filter (fun d => T.vert d = v)).card := by
            have h1 : C_I.filter (fun d => T.vert d = v) = (D_I.filter (fun d => T.vert d = v)).filter (fun d => T.twin d ∈ D_I) := by
              ext d; simp [C_I]; tauto
            have h2 : B_I.filter (fun d => T.vert d = v) = (D_I.filter (fun d => T.vert d = v)).filter (fun d => T.twin d ∉ D_I) := by
              ext d; simp [B_I]; tauto
            rw [h1, h2]; exact Finset.card_filter_add_card_filter_not _
          omega
        -- Construct 3 distinct darts `x1, x2, x3 ∈ B_I` by following balance twice!
        obtain ⟨x1, hx1⟩ := hBI_ne
        have hx2_pos : 0 < (B_I.filter (fun d => T.vert d = T.head x1)).card := by
          rw [← hbal (T.head x1)]; exact Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨hx1, rfl⟩⟩
        obtain ⟨x2, hx2f⟩ := Finset.card_pos.mp hx2_pos
        rcases Finset.mem_filter.mp hx2f with ⟨hx2, hx2v⟩
        have h12 : x1 ≠ x2 := fun h => hno_loop x1 ((congrArg T.vert h).trans hx2v)
        have hx2h_ne : T.head x2 ≠ T.vert x1 := fun hh => by
          have heq : x2 = T.twin x1 := hno_par x2 (T.twin x1) hx2v (by unfold DartTri.head; rw [T.twin_invol]; exact hh)
          exact (Finset.mem_filter.mp hx1).2 (heq ▸ (Finset.mem_filter.mp hx2).1)
        have hx3_pos : 0 < (B_I.filter (fun d => T.vert d = T.head x2)).card := by
          rw [← hbal (T.head x2)]; exact Finset.card_pos.mpr ⟨x2, Finset.mem_filter.mpr ⟨hx2, rfl⟩⟩
        obtain ⟨x3, hx3f⟩ := Finset.card_pos.mp hx3_pos
        rcases Finset.mem_filter.mp hx3f with ⟨hx3, hx3v⟩
        have h23 : x2 ≠ x3 := fun h => hno_loop x2 ((congrArg T.vert h).trans hx3v)
        have h13 : x1 ≠ x3 := fun h => hx2h_ne (hx3v.symm.trans (congrArg T.vert h.symm))
        have h3_le : 3 ≤ B_I.card := by
          have hsub : ({x1, x2, x3} : Finset D) ⊆ B_I := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl; exact hx1; exact hx2; exact hx3
          have hc3 : ({x1, x2, x3} : Finset D).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
          exact hc3 ▸ Finset.card_le_card hsub
        omega
    omega
  -- Assemble all 10 clauses of `cycle_enclosure_of_homotopy`:
  refine ⟨intV, E_i.card, Finset.sdiff_disjoint, ?_, ?_, ?_, ?_, ?_, ?_, hEi_plan, ?_, ?_⟩
  · -- Clause 2: neighbors of `u ∈ intV` lie in `intV ∪ C.toFinset`:
    rintro u hu w ⟨d, hdv, hdh⟩
    have hdS : d ∈ S_in := (hint_surr u hu d hdv).1
    have hwVS : w ∈ VS := hdh ▸ hhead_VS d hdS
    by_cases hwC : w ∈ C.toFinset
    · exact Or.inr hwC
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hwVS, hwC⟩)
  · -- Clause 3: `oppLeft d ∈ intV ∧ oppRight d ∈ intV → vert d ∈ intV ∨ head d ∈ intV`:
    intro d hL hR
    by_contra hno
    push Not at hno
    have hnv : T.vert d ∉ intV := hno.1.1
    have hnh : T.head d ∉ intV := hno.1.2
    have hpfS : T.prevF d ∈ S_in := (hint_surr _ hL (T.prevF d) rfl).1
    have hdS : d ∈ S_in := by have := hS_nf _ hpfS; rwa [T.nextF_prevF] at this
    have hvC : T.vert d ∈ C.toFinset := by
      have := Finset.mem_image_of_mem T.vert hdS; by_contra hc; exact hnv (Finset.mem_sdiff.mpr ⟨this, hc⟩)
    have hhC : T.head d ∈ C.toFinset := by
      have := hhead_VS d hdS; by_contra hc; exact hnh (Finset.mem_sdiff.mpr ⟨this, hc⟩)
    have hdB : d ∈ B_in := hno_chord_S d hdS hvC hhC
    have hpf_twS : T.prevF (T.twin d) ∈ S_in := (hint_surr _ hR (T.prevF (T.twin d)) rfl).1
    have htwS : T.twin d ∈ S_in := by have := hS_nf _ hpf_twS; rwa [T.nextF_prevF] at this
    exact (Finset.mem_filter.mp hdB).2 htwS
  · -- Clause 4: `∑ v ∈ intV, deg v = 3t + m - 3 + e_i`:
    have h1 : (∑ v ∈ intV, G.deg v : ℕ) = 3 * intV.card + m - 3 + E_i.card := by omega
    have hcast : ∑ v ∈ intV, (G.deg v : ℤ) = ((∑ v ∈ intV, G.deg v : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, h1]; omega
  · -- Clause 5: `intV.card = 0 → 4 ≤ m → ∃ chord` (impossible under `hCchord`!):
    intro h0 hm4
    have hEi0 : E_i.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      rcases (Finset.mem_filter.mp he).2 with ⟨d, _, _, hv, _⟩
      have := Finset.card_pos.mpr ⟨T.vert d, hv⟩; omega)
    have hEc0 : E_c.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      rcases (Finset.mem_filter.mp he).2 with ⟨d, _, _, ⟨hv, _⟩ | ⟨_, hh⟩⟩
      · have := Finset.card_pos.mpr ⟨T.vert d, hv⟩; omega
      · have := Finset.card_pos.mpr ⟨T.head d, hh⟩; omega)
    omega
  · -- Clause 6: `intV.card = 1 → E_i.card = 0`:
    intro h1
    by_contra hne
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E_i.card)
    rcases (Finset.mem_filter.mp he).2 with ⟨d, _, _, hv, hh⟩
    have hsub : ({T.vert d, T.head d} : Finset V) ⊆ intV := by
      intro v hv'; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl; exact hv; exact hh
    have h2 : 2 ≤ intV.card := by
      calc 2 = ({T.vert d, T.head d} : Finset V).card := (Finset.card_pair (hno_loop d)).symm
        _ ≤ intV.card := Finset.card_le_card hsub
    omega
  · -- Clause 7: `intV.card = 2 → E_i.card ≤ 1 ∧ (E_i.card = 1 → ∃ u, w ∈ intV, u ≠ w ∧ adj u w)`:
    intro h2
    obtain ⟨u, w, huw, hint_eq⟩ := Finset.card_eq_two.mp h2
    refine ⟨?_, ?_⟩
    · refine Finset.card_le_one.mpr fun e1 he1 e2 he2 => ?_
      rcases (Finset.mem_filter.mp he1).2 with ⟨d1, _, rfl, hv1, hh1⟩
      rcases (Finset.mem_filter.mp he2).2 with ⟨d2, _, rfl, hv2, hh2⟩
      rw [hint_eq, Finset.mem_insert, Finset.mem_singleton] at hv1 hh1 hv2 hh2
      rcases hv1 with hv1 | hv1 <;> rcases hh1 with hh1 | hh1
      · exact absurd (hv1.trans hh1.symm) (hno_loop d1)
      · rcases hv2 with hv2 | hv2 <;> rcases hh2 with hh2 | hh2
        · exact absurd (hv2.trans hh2.symm) (hno_loop d2)
        · rw [hno_par d1 d2 (hv1.trans hv2.symm) (hh1.trans hh2.symm)]
        · have heq := hno_par d1 (T.twin d2) (hv1.trans hh2.symm) (hh1.trans (by unfold DartTri.head; rw [T.twin_invol]; exact hv2.symm))
          rw [heq, T.twin_invol, Sym2.eq_swap]
        · exact absurd (hv2.trans hh2.symm) (hno_loop d2)
      · rcases hv2 with hv2 | hv2 <;> rcases hh2 with hh2 | hh2
        · exact absurd (hv2.trans hh2.symm) (hno_loop d2)
        · have heq := hno_par (T.twin d1) d2 (hh1.trans hv2.symm) (by unfold DartTri.head; rw [T.twin_invol]; exact hv1.trans hh2.symm)
          rw [← heq, T.twin_invol, Sym2.eq_swap]
        · rw [hno_par d1 d2 (hv1.trans hv2.symm) (hh1.trans hh2.symm)]
        · exact absurd (hv2.trans hh2.symm) (hno_loop d2)
      · exact absurd (hv1.trans hh1.symm) (hno_loop d1)
    · intro h1
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E_i.card)
      rcases (Finset.mem_filter.mp he).2 with ⟨d, _, _, hv, hh⟩
      exact ⟨T.vert d, hv, T.head d, hh, hno_loop d, ⟨d, rfl, rfl⟩⟩
  · -- Clause 9: `intV.card = 1 → ∀ u ∈ intV, ∀ v ∈ C.toFinset, adj u v`:
    intro h1 u hu v hv
    have hint_eq : intV = {u} := (Finset.card_eq_one.mp h1).elim fun x hx => by
      have : u = x := Finset.mem_singleton.mp (hx ▸ hu); subst this; exact hx
    have hEi0 : E_i.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      rcases (Finset.mem_filter.mp he).2 with ⟨d, _, _, hv', hh'⟩
      rw [hint_eq, Finset.mem_singleton] at hv' hh'; exact hno_loop d (hv'.trans hh'.symm))
    have hEc_m : E_c.card = m := by omega
    let D_ic := (S_in.filter (fun d => T.vert d ∈ intV)).filter (fun d => T.head d ∉ intV)
    have hDic_m : D_ic.card = m := by
      rw [← hEc_m]
      refine Finset.card_bij (fun d _ => s(d, T.twin d)) ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd1, hh⟩
        rcases Finset.mem_filter.mp hd1 with ⟨hdS, hv'⟩
        have hhC : T.head d ∈ C.toFinset := by
          have := hhead_VS d hdS; by_contra hnc; exact hh (Finset.mem_sdiff.mpr ⟨this, hnc⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hdS, d, hdS, rfl, Or.inl ⟨hv', hhC⟩⟩
      · intro d1 h1' d2 h2' heq
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exfalso
          have h' : T.head d2 = T.vert d1 := by unfold DartTri.head; rw [← h]
          exact (Finset.mem_filter.mp h2').2 (by rw [h']; exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).2)
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨d, hdS, rfl, ⟨hv', hhC⟩ | ⟨hvC, hh'⟩⟩
        · exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdS, hv'⟩, fun h => (Finset.mem_sdiff.mp h).2 hhC⟩, rfl⟩
        · have htwS : T.twin d ∈ S_in := (hint_surr _ hh' (T.twin d) rfl).1
          exact ⟨T.twin d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htwS, hh'⟩,
            fun h => by
              have h' : T.vert d ∈ intV := by unfold DartTri.head at h; rwa [T.twin_invol] at h
              exact (Finset.mem_sdiff.mp h').2 hvC⟩,
            by rw [T.twin_invol, Sym2.eq_swap]⟩
    have himg_sub : D_ic.image T.head ⊆ C.toFinset := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      rcases Finset.mem_filter.mp hd with ⟨hd1, hh⟩
      have := hhead_VS d (Finset.mem_filter.mp hd1).1
      by_contra hnc; exact hh (Finset.mem_sdiff.mpr ⟨this, hnc⟩)
    have himg_inj : Set.InjOn T.head D_ic := by
      intro d1 h1' d2 h2' hh
      have hv1 : T.vert d1 = u := Finset.mem_singleton.mp (hint_eq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).2)
      have hv2 : T.vert d2 = u := Finset.mem_singleton.mp (hint_eq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).2)
      exact hno_par d1 d2 (hv1.trans hv2.symm) hh
    have himg_eq : D_ic.image T.head = C.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injOn himg_inj, hDic_m, List.toFinset_card_of_nodup hCnod])
    have hv_img : v ∈ D_ic.image T.head := himg_eq.symm ▸ hv
    rcases Finset.mem_image.mp hv_img with ⟨d, hd, hdh⟩
    exact ⟨d, Finset.mem_singleton.mp (hint_eq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2), hdh⟩
  · -- Clause 10: `intV.card = 0 → C.length = 3 → boundsFace C[0] C[1] C[2]`!
    intro h0 h3
    have hVS_eq : VS = C.toFinset :=
      (Finset.eq_of_subset_of_card_le hC_sub_V (by rw [List.toFinset_card_of_nodup hCnod]; change VS.card ≤ m; omega)).symm
    obtain ⟨d, hdS⟩ := hS_ne
    have hm_set : ∀ x ∈ VS, x = C[0]'(by omega) ∨ x = C[1]'(by omega) ∨ x = C[2]'(by omega) := fun x hx => by
      rw [hVS_eq, List.mem_toFinset] at hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> tauto
    have h0m := hm_set (T.vert d) (Finset.mem_image_of_mem T.vert hdS)
    have h1m := hm_set (T.head d) (hhead_VS d hdS)
    have h2m := hm_set (G.toPlaneTri.oppLeft d) (Finset.mem_image_of_mem T.vert (hS_pf d hdS))
    have h01 : T.vert d ≠ T.head d := hno_loop d
    have h12 : T.head d ≠ G.toPlaneTri.oppLeft d := by
      have h := hno_loop (T.nextF d)
      have hv : T.vert (T.nextF d) = T.head d := T.vert_nextF d
      have hh : T.head (T.nextF d) = G.toPlaneTri.oppLeft d := by
        unfold DartTri.head PlaneTri.oppLeft; rw [← T.vert_nextF]; rfl
      rwa [hv, hh] at h
    have h20 : G.toPlaneTri.oppLeft d ≠ T.vert d := by
      have h := hno_loop (T.prevF d)
      unfold DartTri.head at h; rw [← T.vert_nextF, T.nextF_prevF] at h; exact h
    have hface : G.toPlaneTri.isFace (T.vert d) (T.head d) (G.toPlaneTri.oppLeft d) := ⟨d, rfl, rfl, rfl⟩
    rcases h0m with h0' | h0' | h0' <;> rcases h1m with h1' | h1' | h1' <;> rcases h2m with h2' | h2' | h2'
    all_goals first
      | exact absurd (h0'.trans h1'.symm) h01
      | exact absurd (h1'.trans h2'.symm) h12
      | exact absurd (h2'.trans h0'.symm) h20
      | (rw [h0', h1', h2'] at hface; exact Or.inl hface)
      | (rw [h0', h1', h2'] at hface; exact Or.inl (G.toPlaneTri.isFace_cyc hface))
      | (rw [h0', h1', h2'] at hface; exact Or.inl (G.toPlaneTri.isFace_cyc (G.toPlaneTri.isFace_cyc hface)))
      | (rw [h0', h1', h2'] at hface; exact Or.inr hface)
      | (rw [h0', h1', h2'] at hface; exact Or.inr (G.toPlaneTri.isFace_cyc hface))
      | (rw [h0', h1', h2'] at hface; exact Or.inr (G.toPlaneTri.isFace_cyc (G.toPlaneTri.isFace_cyc hface)))

end JordanSeparation

end Conjectures.ArxivProblems.TriangularMinusOneAux
