import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4Base

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.3d (`ExcessLarge4TwoK2`):
- `deg4_disj_face3_impossible`: weight-inequality helper ruling out a `deg 4` vertex nonadjacent to
  all three vertices of a facial triangle `(c, d, U)` with `deg c, deg d > 6` and `deg U = 6`.
- `no_P4_2K2`: rules out `2 K_2` on `totalP = 4` (all positive vertices of `deg 7`).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7.3.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge4TwoK2

variable {D V : Type*}

/-- Weight inequality helper: no `deg 4` vertex `M` can be nonadjacent to all three vertices of a
facial triangle `(c, d, U)` where `6 < deg c`, `6 < deg d`, and `deg U = 6`. -/
lemma deg4_disj_face3_impossible (G : PhysPlane D V) {c d U M : V}
    (hcd_ne : c ≠ d) (hcU_ne : c ≠ U) (hdU_ne : d ≠ U)
    (hdc : 6 < G.deg c) (hdd : 6 < G.deg d) (hdU : G.deg U = 6) (hdM : G.deg M = 4)
    (hbf : G.toPlaneTri.boundsFace c d U)
    (hMc : ¬ G.toPlaneTri.adj M c) (hMd : ¬ G.toPlaneTri.adj M d) (hMU : ¬ G.toPlaneTri.adj M U) :
    False := by
  have hdeg4 : ∀ v : V, 4 ≤ G.deg v := G.deg_ge_four
  have hM_ne_c : M ≠ c := fun h => by rw [h] at hdM; omega
  have hM_ne_d : M ≠ d := fun h => by rw [h] at hdM; omega
  have hM_ne_U : M ≠ U := fun h => by rw [h] at hdM; omega
  let a : V → ℝ := fun v => if v = c ∨ v = d ∨ v = U then 1 else if v = M then -1 else 0
  have ha_ge : ∀ v : V, v ≠ M → 0 ≤ a v := fun v hv => by
    dsimp only [a]; split_ifs <;> norm_num
  have ha_le : ∀ v : V, a v ≤ 1 := fun v => by
    dsimp only [a]; split_ifs <;> norm_num
  have ha_bounds : ∀ v : V, -1 ≤ a v ∧ a v ≤ 1 := fun v => by
    dsimp only [a]; split_ifs <;> norm_num
  have ha_in : ∀ v : V, v = c ∨ v = d ∨ v = U → a v = 1 := fun v hv => by
    dsimp only [a]; simp [hv]
  have ha_M : a M = -1 := by
    dsimp only [a]; simp [hM_ne_c, hM_ne_d, hM_ne_U]
  have hno_adj_M : ∀ v : V, (v = c ∨ v = d ∨ v = U) → ¬ G.toPlaneTri.adj M v := by
    intro v hv; rcases hv with rfl | rfl | rfl
    · exact hMc
    · exact hMd
    · exact hMU
  have hlt := G.weight_lt_ten_thirds a
    (fun e => by
      unfold PlaneTri.faceExpr
      by_cases hL : G.toPlaneTri.oppLeft e = M
      · have hv_not : ¬ (G.T.vert e = c ∨ G.T.vert e = d ∨ G.T.vert e = U) := fun hv =>
          hno_adj_M _ hv (G.toPlaneTri.adj_symm (hL ▸ G.toPlaneTri.adj_vert_oppLeft e))
        have hh_not : ¬ (G.T.head e = c ∨ G.T.head e = d ∨ G.T.head e = U) := fun hh =>
          hno_adj_M _ hh (G.toPlaneTri.adj_symm (hL ▸ G.toPlaneTri.adj_head_oppLeft e))
        have hv0 : a (G.T.vert e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hv_not]; split_ifs <;> norm_num
        have hh0 : a (G.T.head e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hh_not]; split_ifs <;> norm_num
        rw [hL, ha_M]; linarith
      · linarith [ha_le (G.T.vert e), ha_le (G.T.head e), ha_ge _ hL])
    (fun e => by
      unfold PlaneTri.edgeExpr
      have hbf_ops := G.boundsFace_adj_and_opp hbf
      by_cases hv : G.T.vert e = c ∨ G.T.vert e = d ∨ G.T.vert e = U
      · by_cases hh : G.T.head e = c ∨ G.T.head e = d ∨ G.T.head e = U
        · have hL_ne : G.toPlaneTri.oppLeft e ≠ M := fun h =>
            hno_adj_M _ hv (G.toPlaneTri.adj_symm (h ▸ G.toPlaneTri.adj_vert_oppLeft e))
          have hR_ne : G.toPlaneTri.oppRight e ≠ M := fun h =>
            hno_adj_M _ hv (G.toPlaneTri.adj_symm (h ▸ G.toPlaneTri.adj_vert_oppRight e))
          have hge1 : 1 ≤ a (G.toPlaneTri.oppLeft e) + a (G.toPlaneTri.oppRight e) := by
            have hne_vh : G.T.vert e ≠ G.T.head e := fun h => G.no_loop e h
            rcases hv with hv' | hv' | hv' <;> rcases hh with hh' | hh' | hh'
            · exact absurd (hv'.trans hh'.symm) hne_vh
            · rcases hbf_ops.2.2.2.1 e (Or.inl ⟨hv', hh'⟩) with hL | hR
              · rw [hL, ha_in U (Or.inr (Or.inr rfl))]; linarith [ha_ge _ hR_ne]
              · rw [hR, ha_in U (Or.inr (Or.inr rfl))]; linarith [ha_ge _ hL_ne]
            · rcases hbf_ops.2.2.2.2.1 e (Or.inl ⟨hv', hh'⟩) with hL | hR
              · rw [hL, ha_in d (Or.inr (Or.inl rfl))]; linarith [ha_ge _ hR_ne]
              · rw [hR, ha_in d (Or.inr (Or.inl rfl))]; linarith [ha_ge _ hL_ne]
            · rcases hbf_ops.2.2.2.1 e (Or.inr ⟨hv', hh'⟩) with hL | hR
              · rw [hL, ha_in U (Or.inr (Or.inr rfl))]; linarith [ha_ge _ hR_ne]
              · rw [hR, ha_in U (Or.inr (Or.inr rfl))]; linarith [ha_ge _ hL_ne]
            · exact absurd (hv'.trans hh'.symm) hne_vh
            · rcases hbf_ops.2.2.2.2.2 e (Or.inl ⟨hv', hh'⟩) with hL | hR
              · rw [hL, ha_in c (Or.inl rfl)]; linarith [ha_ge _ hR_ne]
              · rw [hR, ha_in c (Or.inl rfl)]; linarith [ha_ge _ hL_ne]
            · rcases hbf_ops.2.2.2.2.1 e (Or.inr ⟨hv', hh'⟩) with hL | hR
              · rw [hL, ha_in d (Or.inr (Or.inl rfl))]; linarith [ha_ge _ hR_ne]
              · rw [hR, ha_in d (Or.inr (Or.inl rfl))]; linarith [ha_ge _ hL_ne]
            · rcases hbf_ops.2.2.2.2.2 e (Or.inr ⟨hv', hh'⟩) with hL | hR
              · rw [hL, ha_in c (Or.inl rfl)]; linarith [ha_ge _ hR_ne]
              · rw [hR, ha_in c (Or.inl rfl)]; linarith [ha_ge _ hL_ne]
            · exact absurd (hv'.trans hh'.symm) hne_vh
          linarith [ha_le (G.T.vert e), ha_le (G.T.head e)]
        · have hL_ne : G.toPlaneTri.oppLeft e ≠ M := fun h =>
            hno_adj_M _ hv (G.toPlaneTri.adj_symm (h ▸ G.toPlaneTri.adj_vert_oppLeft e))
          have hR_ne : G.toPlaneTri.oppRight e ≠ M := fun h =>
            hno_adj_M _ hv (G.toPlaneTri.adj_symm (h ▸ G.toPlaneTri.adj_vert_oppRight e))
          have hh0 : a (G.T.head e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hh]; split_ifs <;> norm_num
          linarith [ha_le (G.T.vert e), ha_ge _ hL_ne, ha_ge _ hR_ne]
      · by_cases hh : G.T.head e = c ∨ G.T.head e = d ∨ G.T.head e = U
        · have hL_ne : G.toPlaneTri.oppLeft e ≠ M := fun h =>
            hno_adj_M _ hh (G.toPlaneTri.adj_symm (h ▸ G.toPlaneTri.adj_head_oppLeft e))
          have hR_ne : G.toPlaneTri.oppRight e ≠ M := fun h =>
            hno_adj_M _ hh (G.toPlaneTri.adj_symm (h ▸ G.toPlaneTri.adj_head_oppRight e))
          have hv0 : a (G.T.vert e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hv]; split_ifs <;> norm_num
          linarith [ha_le (G.T.head e), ha_ge _ hL_ne, ha_ge _ hR_ne]
        · have hv0 : a (G.T.vert e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hv]; split_ifs <;> norm_num
          have hh0 : a (G.T.head e) ≤ 0 := by dsimp only [a]; rw [ite_eq_right hh]; split_ifs <;> norm_num
          have hne_LR : G.toPlaneTri.oppLeft e ≠ G.toPlaneTri.oppRight e :=
            G.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 e
          have hge_m1 : -1 ≤ a (G.toPlaneTri.oppLeft e) + a (G.toPlaneTri.oppRight e) := by
            by_cases hL : G.toPlaneTri.oppLeft e = M
            · have hR_ne : G.toPlaneTri.oppRight e ≠ M := fun h => hne_LR (hL.trans h.symm)
              rw [hL, ha_M]; linarith [ha_ge _ hR_ne]
            · linarith [ha_ge _ hL, (ha_bounds (G.toPlaneTri.oppRight e)).1]
          linarith)
    (fun v hv => by
      obtain ⟨e, hev, hwp, hwn, _, _⟩ := G.wall_three_sectors v hv
      have hv_iter : ∀ n : ℕ, G.T.vert (G.T.rotV^[n] e) = v := fun n => by
        induction n with
        | zero => exact hev
        | succ n ih => rw [Function.iterate_succ_apply', G.T.vert_rotV, ih]
      have hadj_wp : G.toPlaneTri.adj v (G.wPrev v) := ⟨e, hev, hwp⟩
      have hadj_wn : G.toPlaneTri.adj v (G.wNext v) := ⟨G.T.rotV^[3] e, hv_iter 3, hwn⟩
      by_cases hvin : v = c ∨ v = d ∨ v = U
      · have hwp_ne : G.wPrev v ≠ M := fun h => hno_adj_M _ hvin (G.toPlaneTri.adj_symm (h ▸ hadj_wp))
        have hwn_ne : G.wNext v ≠ M := fun h => hno_adj_M _ hvin (G.toPlaneTri.adj_symm (h ▸ hadj_wn))
        have h1 : a v - a (G.wNext v) ≤ 1 := by linarith [ha_le v, ha_ge _ hwn_ne]
        have h2 : a v - a (G.wPrev v) ≤ 1 := by linarith [ha_le v, ha_ge _ hwp_ne]
        linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) h1, max_le (by norm_num : (0 : ℝ) ≤ 1) h2]
      · have hv0 : a v ≤ 0 := by dsimp only [a]; rw [ite_eq_right hvin]; split_ifs <;> norm_num
        have h1 : a v - a (G.wNext v) ≤ 1 := by linarith [(ha_bounds (G.wNext v)).1]
        have h2 : a v - a (G.wPrev v) ≤ 1 := by linarith [(ha_bounds (G.wPrev v)).1]
        linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) h1, max_le (by norm_num : (0 : ℝ) ≤ 1) h2])
  have hmem_supp : ∀ v : V, G.deg v ≠ 6 → v ∈ G.suppV := fun v hv => by
    by_contra h; have h0 := G.toPlaneTri.defc_eq_zero_of_notMem h; unfold PlaneTri.defc at h0; omega
  have hsigma : 4 ≤ G.toPlaneTri.sigma a := by
    let S3 : Finset V := {c, d, M}
    have hS3_sub : S3 ⊆ G.suppV := fun v hv => by
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h
      · rw [h]; exact hmem_supp c (by omega)
      · rw [h]; exact hmem_supp d (by omega)
      · rw [h]; exact hmem_supp M (by omega)
    have hsum_eq : G.toPlaneTri.sigma a = ∑ v ∈ S3, a v * (G.toPlaneTri.defc v : ℝ) := by
      unfold PlaneTri.sigma; symm
      refine Finset.sum_subset hS3_sub fun v _ hnot => ?_
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hU : v = U
      · subst hU; unfold PlaneTri.defc; rw [hdU]; norm_num
      · have hav : a v = 0 := by dsimp only [a]; simp [hnot.1, hnot.2.1, hnot.2.2, hU]
        rw [hav]; ring
    rw [hsum_eq, Finset.sum_insert (by simp [hcd_ne, hM_ne_c.symm]),
        Finset.sum_insert (by simp [hM_ne_d.symm]), Finset.sum_singleton]
    rw [ha_in c (Or.inl rfl), ha_in d (Or.inr (Or.inl rfl)), ha_M]
    unfold PlaneTri.defc
    have hc_def : (1 : ℝ) ≤ (G.deg c : ℝ) - 6 := by exact_mod_cast (show (1 : ℤ) ≤ (G.deg c : ℤ) - 6 by omega)
    have hd_def : (1 : ℝ) ≤ (G.deg d : ℝ) - 6 := by exact_mod_cast (show (1 : ℤ) ≤ (G.deg d : ℤ) - 6 by omega)
    have hM_def : (G.deg M : ℝ) - 6 = -2 := by rw [hdM]; norm_num
    push_cast; linarith
  linarith

/-- Neighbor-set cardinality bound: any `Finset` of neighbors of `v` has cardinality `≤ deg v`. -/
private lemma card_nbrs_le_deg (G : PhysPlane D V) {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.toPlaneTri.adj v u) : S.card ≤ G.deg v := by
  obtain ⟨dv, hdv⟩ := G.exists_dart v
  let Nv : Finset V := (Finset.range (G.deg v)).image (fun i => G.T.head (G.T.rotV^[i] dv))
  have hsub : S ⊆ Nv := fun u hu => by
    obtain ⟨e, he1, he2⟩ := hS u hu
    obtain ⟨k, hk, hkeq⟩ := G.rotV_trans dv e (hdv.trans he1.symm)
    rw [hdv] at hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [hkeq, he2]⟩
  calc S.card ≤ Nv.card := Finset.card_le_card hsub
    _ ≤ (Finset.range (G.deg v)).card := Finset.card_image_le
    _ = G.deg v := Finset.card_range _

/-- Exact neighbor finset `Nv` of `v` via its `rotV` orbit. -/
private lemma exists_nbr_finset (G : PhysPlane D V) (v : V) :
    ∃ Nv : Finset V, ∀ u : V, u ∈ Nv ↔ G.toPlaneTri.adj v u := by
  obtain ⟨dv, hdv⟩ := G.exists_dart v
  refine ⟨(Finset.range (G.deg v)).image (fun i => G.T.head (G.T.rotV^[i] dv)), fun u => ?_⟩
  constructor
  · intro hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hv_iter : ∀ n : ℕ, G.T.vert (G.T.rotV^[n] dv) = v := fun n => by
      induction n with
      | zero => exact hdv
      | succ n ih => rw [Function.iterate_succ_apply', G.T.vert_rotV, ih]
    exact ⟨G.T.rotV^[i] dv, hv_iter i, rfl⟩
  · rintro ⟨e, he1, he2⟩
    obtain ⟨k, hk, hkeq⟩ := G.rotV_trans dv e (hdv.trans he1.symm)
    rw [hdv] at hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [hkeq, he2]⟩

/-- Cyclic link `f : Fin k → D` around a vertex `v` of degree `k` (`k ≥ 1`). -/
private lemma link_of_deg (G : PhysPlane D V) {v : V} {k : ℕ} (hk : G.deg v = k) :
    ∃ f : Fin k → D,
      (∀ i : Fin k, G.T.vert (f i) = v) ∧
      Function.Injective (fun i => G.T.head (f i)) ∧
      (∀ i : Fin k, G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by have := G.deg_pos v; omega)⟩))) ∧
      (∀ x : V, G.toPlaneTri.adj v x ↔ ∃ i : Fin k, G.T.head (f i) = x) := by
  have hk_pos : 0 < k := by have := G.deg_pos v; omega
  obtain ⟨dv, hdv⟩ := G.exists_dart v
  let f : Fin k → D := fun i => G.T.rotV^[i.val] dv
  have hv_iter : ∀ n : ℕ, G.T.vert (G.T.rotV^[n] dv) = v := fun n => by
    induction n with
    | zero => exact hdv
    | succ n ih => rw [Function.iterate_succ_apply', G.T.vert_rotV, ih]
  refine ⟨f, fun i => hv_iter i.val, ?_, ?_, ?_⟩
  · intro i j hij
    have hpar : f i = f j := G.no_parallel (f i) (f j) ((hv_iter i.val).trans (hv_iter j.val).symm) hij
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h1 : G.T.rotV^[j.val - i.val] (f i) = f i := by
        dsimp only [f]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact hpar.symm
      exact G.rotV_inj_lt (f i) (j.val - i.val) (by omega)
        (by rw [hv_iter, hk]; omega) h1
    · have h1 : G.T.rotV^[i.val - j.val] (f j) = f j := by
        dsimp only [f]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt)]
        exact hpar
      exact G.rotV_inj_lt (f j) (i.val - j.val) (by omega)
        (by rw [hv_iter, hk]; omega) h1
  · intro i
    have hnext : f ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩ = G.T.rotV (f i) := by
      dsimp only [f]
      by_cases hlast : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlast, Function.iterate_succ_apply']
      · have heq : i.val + 1 = k := by omega
        rw [heq, Nat.mod_self, Function.iterate_zero_apply]
        have hstep : G.T.rotV (G.T.rotV^[i.val] dv) = G.T.rotV^[i.val + 1] dv :=
          (Function.iterate_succ_apply' G.T.rotV i.val dv).symm
        rw [hstep, heq, ← hk, ← hdv]
        exact (G.rotV_pow_deg dv).symm
    rw [hnext]
    have hhead_rot : G.T.head (G.T.rotV (f i)) = G.toPlaneTri.oppLeft (f i) := by
      unfold DartTri.head DartTri.rotV PlaneTri.oppLeft; rw [G.T.twin_invol]
    rw [hhead_rot]
    exact G.toPlaneTri.adj_head_oppLeft (f i)
  · intro x; constructor
    · rintro ⟨e, he1, he2⟩
      obtain ⟨m, hm, hmeq⟩ := G.rotV_trans dv e (hdv.trans he1.symm)
      rw [hdv, hk] at hm
      exact ⟨⟨m, hm⟩, by dsimp only [f]; rw [hmeq, he2]⟩
    · rintro ⟨i, hi⟩
      exact ⟨f i, hv_iter i.val, hi⟩

/-- Helper: in a `deg 5` vertex link (`C_5`), we cannot find 4 distinct neighbors `{a, b, c, d}`
with no edges between `{a, b}` and `{c, d}`. -/
private lemma no_deg5_two_disj_pairs (G : PhysPlane D V) {U a b c d : V}
    (hdU : G.deg U = 5)
    (hnod : ([a, b, c, d] : List V).Nodup)
    (hUa : G.toPlaneTri.adj U a) (hUb : G.toPlaneTri.adj U b)
    (hUc : G.toPlaneTri.adj U c) (hUd : G.toPlaneTri.adj U d)
    (hno_ac : ¬ G.toPlaneTri.adj a c) (hno_ad : ¬ G.toPlaneTri.adj a d)
    (hno_bc : ¬ G.toPlaneTri.adj b c) (hno_bd : ¬ G.toPlaneTri.adj b d) : False := by
  obtain ⟨f, _, hf_inj, hf_adj, hf_iff⟩ := link_of_deg G hdU
  obtain ⟨ia, hia⟩ := (hf_iff a).mp hUa
  obtain ⟨ib, hib⟩ := (hf_iff b).mp hUb
  obtain ⟨ic, hic⟩ := (hf_iff c).mp hUc
  obtain ⟨id_, hid⟩ := (hf_iff d).mp hUd
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have hne_ab : ia ≠ ib := fun h => hn.1 (Or.inl (hia.symm.trans (h ▸ hib)))
  have hne_ac : ia ≠ ic := fun h => hn.1 (Or.inr (Or.inl (hia.symm.trans (h ▸ hic))))
  have hne_ad : ia ≠ id_ := fun h => hn.1 (Or.inr (Or.inr (hia.symm.trans (h ▸ hid))))
  have hne_bc : ib ≠ ic := fun h => hn.2.1 (Or.inl (hib.symm.trans (h ▸ hic)))
  have hne_bd : ib ≠ id_ := fun h => hn.2.1 (Or.inr (hib.symm.trans (h ▸ hid)))
  have hne_cd : ic ≠ id_ := fun h => hn.2.2.1 (hic.symm.trans (h ▸ hid))
  let nxt : Fin 5 → Fin 5 := fun i => ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
  have hno_step : ∀ i j : Fin 5, ¬ G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f j)) →
      j ≠ nxt i ∧ i ≠ nxt j := fun i j hno =>
    ⟨fun h => hno (h ▸ hf_adj i), fun h => hno (G.toPlaneTri.adj_symm (h ▸ hf_adj j))⟩
  have h1 := hno_step ia ic (by rw [hia, hic]; exact hno_ac)
  have h2 := hno_step ia id_ (by rw [hia, hid]; exact hno_ad)
  have h3 := hno_step ib ic (by rw [hib, hic]; exact hno_bc)
  have h4 := hno_step ib id_ (by rw [hib, hid]; exact hno_bd)
  have hdec0 : ∀ j k l : Fin 5,
      (0 : Fin 5) ≠ j → (0 : Fin 5) ≠ k → (0 : Fin 5) ≠ l → j ≠ k → j ≠ l → k ≠ l →
      k ≠ 1 → (0 : Fin 5) ≠ k + 1 → l ≠ 1 → (0 : Fin 5) ≠ l + 1 →
      k ≠ j + 1 → j ≠ k + 1 → l ≠ j + 1 → j ≠ l + 1 → False := by decide
  have hsub : ∀ x y : Fin 5, x ≠ y → x - ia ≠ y - ia := fun x y h heq => h (sub_left_inj.mp heq)
  have hnxt_eq : ∀ i : Fin 5, nxt i = i + 1 := fun i => Fin.ext rfl
  have h1' := (show ic ≠ ia + 1 ∧ ia ≠ ic + 1 from ⟨hnxt_eq ia ▸ h1.1, hnxt_eq ic ▸ h1.2⟩)
  have h2' := (show id_ ≠ ia + 1 ∧ ia ≠ id_ + 1 from ⟨hnxt_eq ia ▸ h2.1, hnxt_eq id_ ▸ h2.2⟩)
  have h3' := (show ic ≠ ib + 1 ∧ ib ≠ ic + 1 from ⟨hnxt_eq ib ▸ h3.1, hnxt_eq ic ▸ h3.2⟩)
  have h4' := (show id_ ≠ ib + 1 ∧ ib ≠ id_ + 1 from ⟨hnxt_eq ib ▸ h4.1, hnxt_eq id_ ▸ h4.2⟩)
  have hsh : ∀ x y : Fin 5, y ≠ x + 1 → y - ia ≠ (x - ia) + 1 := fun x y h heq => by
    apply h; have := congrArg (· + ia) heq; simpa [sub_add_cancel, add_right_comm] using this
  exact hdec0 (ib - ia) (ic - ia) (id_ - ia)
    (by simpa [sub_self] using hsub ia ib hne_ab)
    (by simpa [sub_self] using hsub ia ic hne_ac)
    (by simpa [sub_self] using hsub ia id_ hne_ad)
    (hsub ib ic hne_bc) (hsub ib id_ hne_bd) (hsub ic id_ hne_cd)
    (by simpa [sub_self] using hsh ia ic h1'.1)
    (by simpa [sub_self] using hsh ic ia h1'.2)
    (by simpa [sub_self] using hsh ia id_ h2'.1)
    (by simpa [sub_self] using hsh id_ ia h2'.2)
    (hsh ib ic h3'.1) (hsh ic ib h3'.2) (hsh ib id_ h4'.1) (hsh id_ ib h4'.2)

/-- Helper: in a `deg 4` vertex link (`C_4`), we cannot have 3 distinct neighbors `{a, b, c}`
where `c` is nonadjacent to both `a` and `b`. -/
private lemma no_deg4_nbr_nonadj_pair (G : PhysPlane D V) {M a b c : V}
    (hdM : G.deg M = 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hMa : G.toPlaneTri.adj M a) (hMb : G.toPlaneTri.adj M b) (hMc : G.toPlaneTri.adj M c)
    (hno_ac : ¬ G.toPlaneTri.adj a c) (hno_bc : ¬ G.toPlaneTri.adj b c) : False := by
  obtain ⟨f, _, _, hf_adj, hf_iff⟩ := link_of_deg G hdM
  obtain ⟨ia, hia⟩ := (hf_iff a).mp hMa
  obtain ⟨ib, hib⟩ := (hf_iff b).mp hMb
  obtain ⟨ic, hic⟩ := (hf_iff c).mp hMc
  have hne_ab : ia ≠ ib := fun h => hab (hia.symm.trans (h ▸ hib))
  have hne_ac : ia ≠ ic := fun h => hac (hia.symm.trans (h ▸ hic))
  have hne_bc : ib ≠ ic := fun h => hbc (hib.symm.trans (h ▸ hic))
  let nxt : Fin 4 → Fin 4 := fun i => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
  have hno_step : ∀ i j : Fin 4, ¬ G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f j)) →
      j ≠ nxt i ∧ i ≠ nxt j := fun i j hno =>
    ⟨fun h => hno (h ▸ hf_adj i), fun h => hno (G.toPlaneTri.adj_symm (h ▸ hf_adj j))⟩
  have h1 := hno_step ia ic (by rw [hia, hic]; exact hno_ac)
  have h2 := hno_step ib ic (by rw [hib, hic]; exact hno_bc)
  have hdec : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      k ≠ i + 1 → i ≠ k + 1 → k ≠ j + 1 → j ≠ k + 1 → False := by decide
  have hnxt_eq : ∀ i : Fin 4, nxt i = i + 1 := fun i => Fin.ext (by
    dsimp only [nxt]; change (i.val + 1) % 4 = (i.val + 1) % 4; rfl)
  exact hdec ia ib ic hne_ab hne_ac hne_bc
    (hnxt_eq ia ▸ h1.1) (hnxt_eq ic ▸ h1.2) (hnxt_eq ib ▸ h2.1) (hnxt_eq ic ▸ h2.2)

/-- **No `2 K_2` on `totalP = 4`** (all four positive vertices of degree `7`). -/
theorem no_P4_2K2 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (hnod : ([a, b, c, d] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hab : G_p.toPlaneTri.adj a b) (hcd : G_p.toPlaneTri.adj c d)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d)
    (hno_bc : ¬ G_p.toPlaneTri.adj b c) (hno_bd : ¬ G_p.toPlaneTri.adj b d) : False := by
  have hP4_le : 4 ≤ G_p.toPlaneTri.totalP := by omega
  have hdeg4 : ∀ v : V, 4 ≤ G_p.deg v := G_p.deg_ge_four
  have hmem_supp : ∀ (G' : PlaneTri D V) (v : V), G'.deg v ≠ 6 → v ∈ G'.suppV := fun G' v hv => by
    by_contra h; have h0 := G'.defc_eq_zero_of_notMem h; unfold PlaneTri.defc at h0; omega
  have hkill_ab_crit : ∀ {a b c d : V},
      ([a, b, c, d] : List V).Nodup →
      (G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7) →
      G_p.toPlaneTri.adj a b → G_p.toPlaneTri.adj c d →
      ¬ G_p.toPlaneTri.adj a c → ¬ G_p.toPlaneTri.adj a d →
      ¬ G_p.toPlaneTri.adj b c → ¬ G_p.toPlaneTri.adj b d →
      G_p.isCriticalEdge a b → False := by
    intro a b c d hnod hdeg7 hab hcd hno_ac hno_ad hno_bc hno_bd hcrit_ab
    have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
    have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
    have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
    have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
    have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
    have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
    have h_cd : c ≠ d := hn.2.2.1
    have hpos_only : ∀ v : V, 6 < G_p.deg v → v = a ∨ v = b ∨ v = c ∨ v = d := fun v hv => by
      by_contra hno; push Not at hno
      have hsub : ({v, a, b, c, d} : Finset V) ⊆ G_p.suppV := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h | h | h
        · rw [h]; exact hmem_supp G_p.toPlaneTri v (by omega)
        · rw [h]; exact hmem_supp G_p.toPlaneTri a (by omega)
        · rw [h]; exact hmem_supp G_p.toPlaneTri b (by omega)
        · rw [h]; exact hmem_supp G_p.toPlaneTri c (by omega)
        · rw [h]; exact hmem_supp G_p.toPlaneTri d (by omega)
      have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.posExc) hsub
      rw [Finset.sum_insert (by simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]),
          Finset.sum_insert (by simp [h_ab, h_ac, h_ad]),
          Finset.sum_insert (by simp [h_bc, h_bd]),
          Finset.sum_insert (by simp [h_cd]), Finset.sum_singleton] at hs
      change _ ≤ G_p.toPlaneTri.totalP at hs; rw [hP4] at hs; unfold PlaneTri.posExc at hs; omega
    -- `c-d` cannot be critical (else `no_P4_crit_matching`).
    have hnc_cd : ¬ G_p.isCriticalEdge c d := fun hcrit_cd => by
      obtain ⟨d1, h1v, h1h, h1pa, h1pb, h1L, h1R⟩ := crit_dart G_p hcrit_ab
      obtain ⟨d2, h2v, h2h, h2pc, h2pd, h2L, h2R⟩ := crit_dart G_p hcrit_cd
      refine no_P4_crit_matching G G_p hG hP4 (d1 := d1) (d2 := d2) ⟨?_, ?_⟩
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨h1v ▸ h1pa, h1h ▸ h1pb, h1L, h1R⟩
        · exact ⟨h2v ▸ h2pc, h2h ▸ h2pd, h2L, h2R⟩
      · exact List.Pairwise.cons (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
          rw [h1v, h1h, h2v, h2h]; exact ⟨h_ac, h_ad, h_bc, h_bd⟩)
          (List.Pairwise.cons (by simp) List.Pairwise.nil)
    obtain ⟨dab, h1v, h1h, h1pa, h1pb, h1L, h1R⟩ := crit_dart G_p hcrit_ab
    set oL := G_p.toPlaneTri.oppLeft dab
    set oR := G_p.toPlaneTri.oppRight dab
    have hoLR_ne : oL ≠ oR := G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 dab
    have hoLR_nadj : ¬ G_p.toPlaneTri.adj oL oR := G_p.toSimplePlaneTri.not_adj_oppLeft_oppRight hdeg4 dab
    -- Flip `dab` → `G'` has `totalP = 2`, `deg' c = deg' d = 7`, `5 ≤ deg'`.
    obtain ⟨G', hP'2, hdeg'4, hdeg'_eq, hout, _, _, _, _⟩ :=
      flip_one_crit G G_p hG hP4 (d := dab) ⟨h1v ▸ h1pa, h1h ▸ h1pb, h1L, h1R⟩
    have hN'2 : G'.toPlaneTri.totalN = 2 := G'.toPlaneTri.totalP_eq_totalN.symm.trans hP'2
    have hdeg'_calc : ∀ v : V, (G'.deg v : ℤ) = (G_p.deg v : ℤ) -
        (if v = a ∨ v = b then 1 else 0) + (if v = oL ∨ v = oR then 1 else 0) := fun v => by
      have h := hdeg'_eq v; rw [h1v, h1h] at h; exact h
    have hoL_not4 : oL ≠ a ∧ oL ≠ b ∧ oL ≠ c ∧ oL ≠ d :=
      ⟨fun h => by rw [h] at h1L; omega, fun h => by rw [h] at h1L; omega,
       fun h => by rw [h] at h1L; omega, fun h => by rw [h] at h1L; omega⟩
    have hoR_not4 : oR ≠ a ∧ oR ≠ b ∧ oR ≠ c ∧ oR ≠ d :=
      ⟨fun h => by rw [h] at h1R; omega, fun h => by rw [h] at h1R; omega,
       fun h => by rw [h] at h1R; omega, fun h => by rw [h] at h1R; omega⟩
    have hd'c : G'.deg c = 7 := by
      have h := hdeg'_calc c
      simp [h_ac.symm, h_bc.symm, hoL_not4.2.2.1.symm, hoR_not4.2.2.1.symm, hdeg7.2.2.1] at h; omega
    have hd'd : G'.deg d = 7 := by
      have h := hdeg'_calc d
      simp [h_ad.symm, h_bd.symm, hoL_not4.2.2.2.symm, hoR_not4.2.2.2.symm, hdeg7.2.2.2] at h; omega
    have hpos'_only : ∀ v : V, 6 < G'.deg v → v = c ∨ v = d := fun v hv => by
      by_contra hno; push Not at hno
      have hsub : ({v, c, d} : Finset V) ⊆ G'.suppV := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h
        · rw [h]; exact hmem_supp G'.toPlaneTri v (by omega)
        · rw [h]; exact hmem_supp G'.toPlaneTri c (by omega)
        · rw [h]; exact hmem_supp G'.toPlaneTri d (by omega)
      have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.posExc) hsub
      rw [Finset.sum_insert (by simp [hno.1, hno.2]), Finset.sum_pair h_cd] at hs
      change _ ≤ G'.toPlaneTri.totalP at hs; rw [hP'2] at hs; unfold PlaneTri.posExc at hs; omega
    have hdeg'5 : ∀ v : V, 5 ≤ G'.deg v := fun v => by
      by_contra hlt; push Not at hlt
      have hv4 : G'.deg v = 4 := by have := hdeg'4 v; omega
      have hsub_exc : G'.suppV.filter (fun u => G'.deg u ≠ 6) ⊆ {c, d, v} := fun u hu => by
        have hne6 := (Finset.mem_filter.mp hu).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hgt : 6 < G'.deg u
        · rcases hpos'_only u hgt with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · by_contra hno; push Not at hno
          have hsub2 : ({v, u} : Finset V) ⊆ G'.suppV := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with h | h
            · rw [h]; exact hmem_supp G'.toPlaneTri v (by omega)
            · rw [h]; exact hmem_supp G'.toPlaneTri u (by omega)
          have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub2
          rw [Finset.sum_pair (Ne.symm hno.2.2)] at hs
          change _ ≤ G'.toPlaneTri.totalN at hs; rw [hN'2] at hs; unfold PlaneTri.negExc at hs; omega
      have hcard3 : (G'.suppV.filter (fun u => G'.deg u ≠ 6)).card < 4 :=
        lt_of_le_of_lt (Finset.card_le_card hsub_exc) (lt_of_le_of_lt Finset.card_le_three (by omega))
      obtain ⟨O, _, _, _, _, _, hO8, _, _, _, _⟩ := lemma_concentrated G' hdeg'4 hP'2 hcard3
      rcases hpos'_only O (by omega) with rfl | rfl <;> omega
    -- Opposites `U₁, U₂` across `c-d`!
    obtain ⟨dcd, hcd_v, hcd_h⟩ := hcd
    set U1 := G_p.toPlaneTri.oppLeft dcd
    set U2 := G_p.toPlaneTri.oppRight dcd
    have hU12_ne : U1 ≠ U2 := G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 dcd
    have hU12_nadj : ¬ G_p.toPlaneTri.adj U1 U2 := G_p.toSimplePlaneTri.not_adj_oppLeft_oppRight hdeg4 dcd
    have hU1_adj : G_p.toPlaneTri.adj c U1 ∧ G_p.toPlaneTri.adj d U1 :=
      ⟨hcd_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dcd, hcd_h ▸ G_p.toPlaneTri.adj_head_oppLeft dcd⟩
    have hU2_adj : G_p.toPlaneTri.adj c U2 ∧ G_p.toPlaneTri.adj d U2 :=
      ⟨hcd_v ▸ G_p.toPlaneTri.adj_vert_oppRight dcd, hcd_h ▸ G_p.toPlaneTri.adj_head_oppRight dcd⟩
    have hU1_not4 : U1 ≠ a ∧ U1 ≠ b ∧ U1 ≠ c ∧ U1 ≠ d :=
      ⟨fun h => hno_ac (h ▸ G_p.toPlaneTri.adj_symm hU1_adj.1),
       fun h => hno_bc (h ▸ G_p.toPlaneTri.adj_symm hU1_adj.1),
       fun h => by have := h ▸ hU1_adj.1; rcases this with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm),
       fun h => by have := h ▸ hU1_adj.2; rcases this with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)⟩
    have hU2_not4 : U2 ≠ a ∧ U2 ≠ b ∧ U2 ≠ c ∧ U2 ≠ d :=
      ⟨fun h => hno_ac (h ▸ G_p.toPlaneTri.adj_symm hU2_adj.1),
       fun h => hno_bc (h ▸ G_p.toPlaneTri.adj_symm hU2_adj.1),
       fun h => by have := h ▸ hU2_adj.1; rcases this with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm),
       fun h => by have := h ▸ hU2_adj.2; rcases this with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)⟩
    have hbf_cdU1 : G_p.toPlaneTri.boundsFace c d U1 := Or.inl ⟨dcd, hcd_v, hcd_h, rfl⟩
    have hbf_cdU2 : G_p.toPlaneTri.boundsFace c d U2 :=
      Or.inr ⟨G_p.T.twin dcd, hcd_h, by unfold DartTri.head; rw [G_p.T.twin_invol]; exact hcd_v, rfl⟩
    -- Transport `boundsFace c d U` to `G'` (since `c, d` avoid `{a, b}`).
    have hnot_dia : ∀ e : D, G_p.T.vert e ≠ a → G_p.T.vert e ≠ b →
        G_p.T.head e ≠ a → G_p.T.head e ≠ b → e ∉ dartDia G_p.T dab := by
      intro e hva hvb hha hhb hmem
      simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hva h1v
      · exact hvb (by rw [G_p.T.vert_nextF]; exact h1h)
      · exact hha (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact h1v)
      · exact hvb h1h
      · exact hva (by rw [G_p.T.vert_nextF, G_p.T.twin_invol]; exact h1v)
      · exact hhb (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]; exact h1h)
    have htrans_bf : ∀ {U : V}, U ≠ a → U ≠ b →
        G_p.toPlaneTri.boundsFace c d U → G'.toPlaneTri.boundsFace c d U := by
      intro U hUa hUb hbfU
      have htf : ∀ {p q : V}, p ≠ a → p ≠ b → q ≠ a → q ≠ b →
          G_p.toPlaneTri.isFace p q U → G'.toPlaneTri.isFace p q U := by
        intro p q hpa hpb hqa hqb ⟨e, hpe, hqe, hUe⟩
        have he_out : e ∉ dartDia G_p.T dab :=
          hnot_dia e (hpe ▸ hpa) (hpe ▸ hpb) (hqe ▸ hqa) (hqe ▸ hqb)
        have hpf_out : G_p.T.prevF e ∉ dartDia G_p.T dab :=
          hnot_dia (G_p.T.prevF e)
            (by change G_p.toPlaneTri.oppLeft e ≠ a; rw [hUe]; exact hUa)
            (by change G_p.toPlaneTri.oppLeft e ≠ b; rw [hUe]; exact hUb)
            (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF, hpe]; exact hpa)
            (by unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF, hpe]; exact hpb)
        refine ⟨e, (hout e he_out).2.2.2.1.trans hpe, (hout e he_out).2.2.2.2.trans hqe, ?_⟩
        unfold PlaneTri.oppLeft
        rw [(hout e he_out).2.2.1, (hout (G_p.T.prevF e) hpf_out).2.2.2.1]
        exact hUe
      rcases hbfU with h1 | h2
      · exact Or.inl (htf h_ac.symm h_bc.symm h_ad.symm h_bd.symm h1)
      · exact Or.inr (htf h_ad.symm h_bd.symm h_ac.symm h_bc.symm h2)
    -- Show both `U₁` and `U₂` have `G_p.deg = 6`!
    have hU_deg6 : ∀ {U : V}, U ≠ a → U ≠ b → U ≠ c → U ≠ d →
        G_p.toPlaneTri.boundsFace c d U → G_p.deg U = 6 := by
      intro U hUa hUb hUc hUd hbfU
      have hle6 : G_p.deg U ≤ 6 := by
        by_contra hgt; push Not at hgt
        rcases hpos_only U hgt with rfl | rfl | rfl | rfl <;> contradiction
      by_contra hne6
      have hlt6 : G_p.deg U < 6 := by omega
      by_cases hkill : (U ≠ oL ∧ U ≠ oR) ∨ G_p.deg U = 4
      · have hd'U : G'.deg U = 5 := by
          have h := hdeg'_calc U
          have h5 := hdeg'5 U
          rcases hkill with ⟨h1, h2⟩ | h4
          · simp [hUa, hUb, h1, h2] at h; omega
          · rw [h4] at h; simp [hUa, hUb] at h; split_ifs at h <;> omega
        -- Find the unique second `deg' = 5` vertex `w2` in `G'`!
        have hw2_ex : ∃ w2 : V, w2 ≠ U ∧ w2 ≠ c ∧ w2 ≠ d ∧ G'.deg w2 = 5 := by
          have hsub1 : ({U} : Finset V) ⊆ G'.suppV := by
            intro x hx; rw [Finset.mem_singleton.mp hx]; exact hmem_supp G'.toPlaneTri U (by omega)
          have hrem := Finset.sum_sdiff hsub1 (f := G'.toPlaneTri.negExc)
          have hUs : ∑ x ∈ ({U} : Finset V), G'.toPlaneTri.negExc x = 1 := by
            rw [Finset.sum_singleton]; unfold PlaneTri.negExc; omega
          change _ + _ = G'.toPlaneTri.totalN at hrem; rw [hUs, hN'2] at hrem
          obtain ⟨w2, hw2_mem, hw2_pos⟩ : ∃ w2 ∈ G'.suppV \ {U}, 0 < G'.toPlaneTri.negExc w2 := by
            by_contra hno; push Not at hno
            have h0 : ∑ x ∈ G'.suppV \ {U}, G'.toPlaneTri.negExc x = 0 :=
              Finset.sum_eq_zero fun x hx => by have := hno x hx; omega
            omega
          have hw2_ne_U : w2 ≠ U := fun h => (Finset.mem_sdiff.mp hw2_mem).2 (Finset.mem_singleton.mpr h)
          have hw2_lt : G'.deg w2 < 6 := by unfold PlaneTri.negExc at hw2_pos; omega
          have hw2_5 : G'.deg w2 = 5 := by have := hdeg'5 w2; omega
          exact ⟨w2, hw2_ne_U, fun h => by rw [h] at hw2_5; omega,
                 fun h => by rw [h] at hw2_5; omega, hw2_5⟩
        obtain ⟨w2, hw2U, hw2c, hw2d, hw2_5⟩ := hw2_ex
        have honly' : ∀ v : V, G'.deg v ≠ 6 → v = c ∨ v = d ∨ v = U ∨ v = w2 := fun v hv => by
          by_cases hgt : 6 < G'.deg v
          · rcases hpos'_only v hgt with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · by_contra hno; push Not at hno
            have hsub3 : ({U, w2, v} : Finset V) ⊆ G'.suppV := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with h | h | h
              · rw [h]; exact hmem_supp G'.toPlaneTri U (by omega)
              · rw [h]; exact hmem_supp G'.toPlaneTri w2 (by omega)
              · rw [h]; exact hmem_supp G'.toPlaneTri v (by omega)
            have hs := Finset.sum_le_sum_of_subset (f := G'.toPlaneTri.negExc) hsub3
            rw [Finset.sum_insert (by simp [hw2U.symm, Ne.symm hno.2.2.1]),
                Finset.sum_insert (by simp [Ne.symm hno.2.2.2]), Finset.sum_singleton] at hs
            change _ ≤ G'.toPlaneTri.totalN at hs; rw [hN'2] at hs; unfold PlaneTri.negExc at hs; omega
        exact no_homotopy_7755_tri G' h_cd hUc.symm hw2c.symm hUd.symm hw2d.symm hw2U.symm
          hd'c hd'd hd'U hw2_5 honly' (htrans_bf hUa hUb hbfU)
      · push Not at hkill
        have hU5 : G_p.deg U = 5 := by have := hdeg4 U; omega
        have hUoL : U = oL ∨ U = oR := by
          by_cases h : U = oL
          · exact Or.inl h
          · exact Or.inr (hkill.1 h)
        have hU_ab : G_p.toPlaneTri.adj U a ∧ G_p.toPlaneTri.adj U b := by
          rcases hUoL with rfl | rfl
          · exact ⟨G_p.toPlaneTri.adj_symm (h1v ▸ G_p.toPlaneTri.adj_vert_oppLeft dab),
                   G_p.toPlaneTri.adj_symm (h1h ▸ G_p.toPlaneTri.adj_head_oppLeft dab)⟩
          · exact ⟨G_p.toPlaneTri.adj_symm (h1v ▸ G_p.toPlaneTri.adj_vert_oppRight dab),
                   G_p.toPlaneTri.adj_symm (h1h ▸ G_p.toPlaneTri.adj_head_oppRight dab)⟩
        have hU_cd : G_p.toPlaneTri.adj U c ∧ G_p.toPlaneTri.adj U d := by
          have ha := G_p.boundsFace_adj_and_opp hbfU
          exact ⟨G_p.toPlaneTri.adj_symm ha.2.1, G_p.toPlaneTri.adj_symm ha.2.2.1⟩
        exact no_deg5_two_disj_pairs G_p hU5 hnod hU_ab.1 hU_ab.2 hU_cd.1 hU_cd.2
          hno_ac hno_ad hno_bc hno_bd
    have hU1_6 : G_p.deg U1 = 6 := hU_deg6 hU1_not4.1 hU1_not4.2.1 hU1_not4.2.2.1 hU1_not4.2.2.2 hbf_cdU1
    have hU2_6 : G_p.deg U2 = 6 := hU_deg6 hU2_not4.1 hU2_not4.2.1 hU2_not4.2.2.1 hU2_not4.2.2.2 hbf_cdU2
    -- Each `U ∈ {U₁, U₂}` is adjacent to EXACTLY ONE of `{a, b}`!
    have hU_xor : ∀ {U : V}, G_p.deg U = 6 →
        U ≠ a → U ≠ b → U ≠ c → U ≠ d →
        G_p.toPlaneTri.boundsFace c d U →
        (G_p.toPlaneTri.adj U a ∧ ¬ G_p.toPlaneTri.adj U b) ∨
        (G_p.toPlaneTri.adj U b ∧ ¬ G_p.toPlaneTri.adj U a) := by
      intro U hU6 hUa hUb hUc hUd hbfU
      have hnot_both : ¬ (G_p.toPlaneTri.adj U a ∧ G_p.toPlaneTri.adj U b) := fun ⟨h1, h2⟩ => by
        rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp h1v h1h
          (G_p.toPlaneTri.adj_symm h1) (G_p.toPlaneTri.adj_symm h2) with hL | hR
        · exact absurd (hL ▸ hU6 : G_p.deg (G_p.toPlaneTri.oppLeft dab) = 6) (ne_of_lt h1L)
        · exact absurd (hR ▸ hU6 : G_p.deg (G_p.toPlaneTri.oppRight dab) = 6) (ne_of_lt h1R)
      have hsome : G_p.toPlaneTri.adj U a ∨ G_p.toPlaneTri.adj U b := by
        by_contra hnone; push Not at hnone
        let X : Finset V := {a, b, c, d, U}
        have hbin := G_p.lemma_binary_edges X {s(a, b)} (fun e he => by
          rcases he with ⟨hve, hhe, hneL, hneR⟩
          have hmemX : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ U ∈ X := by simp [X]
          have hU_adj_cd := G_p.boundsFace_adj_and_opp hbfU
          have hno_cdU : (G_p.T.vert e = c ∨ G_p.T.vert e = d ∨ G_p.T.vert e = U) →
              (G_p.T.head e = c ∨ G_p.T.head e = d ∨ G_p.T.head e = U) → False := fun h1 h2 =>
            no_unsupp_tri3 G_p hmemX.2.2.1 hmemX.2.2.2.1 hmemX.2.2.2.2
              hU_adj_cd.1 hU_adj_cd.2.2.1 hU_adj_cd.2.1 h1 h2 hneL hneR
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hve hhe
          simp only [Finset.mem_singleton]
          by_cases hab_e : (G_p.T.vert e = a ∧ G_p.T.head e = b) ∨ (G_p.T.vert e = b ∧ G_p.T.head e = a)
          · rcases hab_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2]; exact Sym2.eq_swap
          · exfalso
            have hadj : G_p.toPlaneTri.adj (G_p.T.vert e) (G_p.T.head e) := ⟨e, rfl, rfl⟩
            rcases hve with h1 | h1 | h1 | h1 | h1 <;> rcases hhe with h2 | h2 | h2 | h2 | h2
            · exact G_p.no_loop e (h1.trans h2.symm)
            · exact hab_e (Or.inl ⟨h1, h2⟩)
            · rw [h1, h2] at hadj; exact hno_ac hadj
            · rw [h1, h2] at hadj; exact hno_ad hadj
            · rw [h1, h2] at hadj; exact hnone.1 (G_p.toPlaneTri.adj_symm hadj)
            · exact hab_e (Or.inr ⟨h1, h2⟩)
            · exact G_p.no_loop e (h1.trans h2.symm)
            · rw [h1, h2] at hadj; exact hno_bc hadj
            · rw [h1, h2] at hadj; exact hno_bd hadj
            · rw [h1, h2] at hadj; exact hnone.2 (G_p.toPlaneTri.adj_symm hadj)
            · rw [h1, h2] at hadj; exact hno_ac (G_p.toPlaneTri.adj_symm hadj)
            · rw [h1, h2] at hadj; exact hno_bc (G_p.toPlaneTri.adj_symm hadj)
            · exact G_p.no_loop e (h1.trans h2.symm)
            · exact hno_cdU (Or.inl h1) (Or.inr (Or.inl h2))
            · exact hno_cdU (Or.inl h1) (Or.inr (Or.inr h2))
            · rw [h1, h2] at hadj; exact hno_ad (G_p.toPlaneTri.adj_symm hadj)
            · rw [h1, h2] at hadj; exact hno_bd (G_p.toPlaneTri.adj_symm hadj)
            · exact hno_cdU (Or.inr (Or.inl h1)) (Or.inl h2)
            · exact G_p.no_loop e (h1.trans h2.symm)
            · exact hno_cdU (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))
            · rw [h1, h2] at hadj; exact hnone.1 hadj
            · rw [h1, h2] at hadj; exact hnone.2 hadj
            · exact hno_cdU (Or.inr (Or.inr h1)) (Or.inl h2)
            · exact hno_cdU (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2))
            · exact G_p.no_loop e (h1.trans h2.symm))
        rw [Finset.card_singleton,
            Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hUa.symm]),
            Finset.sum_insert (by simp [h_bc, h_bd, hUb.symm]),
            Finset.sum_insert (by simp [h_cd, hUc.symm]),
            Finset.sum_insert (by simp [hUd.symm]), Finset.sum_singleton] at hbin
        unfold PlaneTri.defc at hbin; omega
      rcases hsome with h1 | h2
      · exact Or.inl ⟨h1, fun h => hnot_both ⟨h1, h⟩⟩
      · exact Or.inr ⟨h2, fun h => hnot_both ⟨h, h2⟩⟩
    have hU1_x := hU_xor hU1_6 hU1_not4.1 hU1_not4.2.1 hU1_not4.2.2.1 hU1_not4.2.2.2 hbf_cdU1
    have hU2_x := hU_xor hU2_6 hU2_not4.1 hU2_not4.2.1 hU2_not4.2.2.1 hU2_not4.2.2.2 hbf_cdU2
    -- Case 2: `U₁, U₂` adjacent to opposite vertices of `{a, b}`!
    have hkill_opp : ∀ {U1' U2' : V},
        U1' ≠ U2' → ¬ G_p.toPlaneTri.adj U1' U2' →
        (U1' ≠ a ∧ U1' ≠ b ∧ U1' ≠ c ∧ U1' ≠ d) →
        (U2' ≠ a ∧ U2' ≠ b ∧ U2' ≠ c ∧ U2' ≠ d) →
        G_p.deg U1' = 6 → G_p.deg U2' = 6 →
        G_p.toPlaneTri.adj c U1' → G_p.toPlaneTri.adj d U1' →
        G_p.toPlaneTri.adj c U2' → G_p.toPlaneTri.adj d U2' →
        G_p.toPlaneTri.boundsFace c d U1' → G_p.toPlaneTri.boundsFace c d U2' →
        G_p.toPlaneTri.adj U1' a → ¬ G_p.toPlaneTri.adj U1' b →
        G_p.toPlaneTri.adj U2' b → ¬ G_p.toPlaneTri.adj U2' a → False := by
      intro U1' U2' h12_ne h12_na h1_n4 h2_n4 hdU1' hdU2' hc1 hd1 hc2 hd2 hbf1 hbf2 h1a h1nb h2b h2na
      have hmk_C5 : ∀ {x : V}, x ≠ a → x ≠ b → x ≠ U1' → x ≠ U2' →
          ¬ G_p.toPlaneTri.adj a x → ¬ G_p.toPlaneTri.adj b x →
          G_p.toPlaneTri.adj x U1' → G_p.toPlaneTri.adj x U2' →
          G_p.toPlaneTri.isChordless [a, b, U2', x, U1'] := by
        intro x hxa hxb hx1 hx2 hax hbx hxU1 hxU2
        refine ⟨by simp, by simp [h_ab, h2_n4.1.symm, hxa.symm, h1_n4.1.symm, h2_n4.2.1.symm, hxb.symm, h1_n4.2.1.symm, hx2.symm, h12_ne.symm, hx1], ?_, ?_⟩
        · intro ⟨k, hk⟩; have : k < 5 := hk
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
          · exact hab
          · exact G_p.toPlaneTri.adj_symm h2b
          · exact G_p.toPlaneTri.adj_symm hxU2
          · exact hxU1
          · simp only [List.length_cons, List.length_nil]; exact h1a
        · intro ⟨k, hk⟩ ⟨l, hl⟩ h1 h2
          have hk5 : k < 5 := hk; have hl5 : l < 5 := hl
          have h1' : (k + 1) % 5 ≠ l := h1; have h2' : (l + 1) % 5 ≠ k := h2
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
            rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl | rfl
          all_goals first
            | (rintro ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm))
            | exact absurd rfl h1' | exact absurd rfl h2'
            | exact h2na ∘ G_p.toPlaneTri.adj_symm | exact h2na
            | exact h1nb ∘ G_p.toPlaneTri.adj_symm | exact h1nb
            | exact hax | exact hax ∘ G_p.toPlaneTri.adj_symm
            | exact hbx | exact hbx ∘ G_p.toPlaneTri.adj_symm
            | exact h12_na | exact h12_na ∘ G_p.toPlaneTri.adj_symm
      have hC_c := hmk_C5 h_ac.symm h_bc.symm h1_n4.2.2.1.symm h2_n4.2.2.1.symm hno_ac hno_bc hc1 hc2
      have hC_d := hmk_C5 h_ad.symm h_bd.symm h1_n4.2.2.2.symm h2_n4.2.2.2.symm hno_ad hno_bd hd1 hd2
      have hkill_M4 : ∀ {M w'' : V}, M ≠ w'' → G_p.toPlaneTri.adj M w'' →
          G_p.deg M = 4 → G_p.deg w'' = 5 → False := by
        intro M w'' hMw hMw_adj hM4 hw5
        have hM_ab : G_p.toPlaneTri.adj M a ∧ G_p.toPlaneTri.adj M b := by
          have hno_cd_both : ¬ (G_p.toPlaneTri.adj M c ∧ G_p.toPlaneTri.adj M d) := fun ⟨hmc, hmd⟩ => by
            rcases G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp hcd_v hcd_h
              (G_p.toPlaneTri.adj_symm hmc) (G_p.toPlaneTri.adj_symm hmd) with hL | hR
            · have : U1 = M := hL.symm; rw [← this] at hM4; omega
            · have : U2 = M := hR.symm; rw [← this] at hM4; omega
          have h1 : G_p.toPlaneTri.adj M a ∨ G_p.toPlaneTri.adj M c := by
            by_contra h; push Not at h; exact G_p.deg4_disj_two_pos_impossible (by omega) (by omega) h_ac hno_ac hM4 h.1 h.2
          have h2 : G_p.toPlaneTri.adj M a ∨ G_p.toPlaneTri.adj M d := by
            by_contra h; push Not at h; exact G_p.deg4_disj_two_pos_impossible (by omega) (by omega) h_ad hno_ad hM4 h.1 h.2
          have h3 : G_p.toPlaneTri.adj M b ∨ G_p.toPlaneTri.adj M c := by
            by_contra h; push Not at h; exact G_p.deg4_disj_two_pos_impossible (by omega) (by omega) h_bc hno_bc hM4 h.1 h.2
          have h4 : G_p.toPlaneTri.adj M b ∨ G_p.toPlaneTri.adj M d := by
            by_contra h; push Not at h; exact G_p.deg4_disj_two_pos_impossible (by omega) (by omega) h_bd hno_bd hM4 h.1 h.2
          refine ⟨?_, ?_⟩
          · by_contra hna; exact hno_cd_both ⟨h1.resolve_left hna, h2.resolve_left hna⟩
          · by_contra hnb; exact hno_cd_both ⟨h3.resolve_left hnb, h4.resolve_left hnb⟩
        have hM_nc : ¬ G_p.toPlaneTri.adj M c := fun hmc =>
          no_deg4_nbr_nonadj_pair G_p hM4 h_ab h_ac h_bc hM_ab.1 hM_ab.2 hmc hno_ac hno_bc
        have hM_nd : ¬ G_p.toPlaneTri.adj M d := fun hmd =>
          no_deg4_nbr_nonadj_pair G_p hM4 h_ab h_ad h_bd hM_ab.1 hM_ab.2 hmd hno_ad hno_bd
        have hnot_both_U : ¬ (G_p.toPlaneTri.adj M U1' ∧ G_p.toPlaneTri.adj M U2') := fun ⟨hmu1, hmu2⟩ => by
          have h5 : ({a, b, w'', U1', U2'} : Finset V).card ≤ G_p.deg M :=
            card_nbrs_le_deg G_p fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl
              · exact hM_ab.1
              · exact hM_ab.2
              · exact hMw_adj
              · exact hmu1
              · exact hmu2
          have hwa : w'' ≠ a := fun h => by rw [h] at hw5; omega
          have hwb : w'' ≠ b := fun h => by rw [h] at hw5; omega
          have hw1 : w'' ≠ U1' := fun h => by rw [h] at hw5; omega
          have hw2 : w'' ≠ U2' := fun h => by rw [h] at hw5; omega
          rw [Finset.card_insert_of_notMem (by simp [h_ab, hwa.symm, h1_n4.1.symm, h2_n4.1.symm]),
              Finset.card_insert_of_notMem (by simp [hwb.symm, h1_n4.2.1.symm, h2_n4.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [hw1, hw2]),
              Finset.card_pair h12_ne] at h5
          omega
        by_cases hmu1 : G_p.toPlaneTri.adj M U1'
        · exact deg4_disj_face3_impossible G_p h_cd h2_n4.2.2.1.symm h2_n4.2.2.2.symm
            (by omega) (by omega) hdU2' hM4 hbf2 hM_nc hM_nd (fun h => hnot_both_U ⟨hmu1, h⟩)
        · exact deg4_disj_face3_impossible G_p h_cd h1_n4.2.2.1.symm h1_n4.2.2.2.symm
            (by omega) (by omega) hdU1' hM4 hbf1 hM_nc hM_nd hmu1
      rcases (G_p.lemma_cycles_4_5 hC_c).2 rfl with ⟨wc, _, hwc5, hwc_all⟩ | ⟨M, w'', hMw, _, _, hMw_adj, hM4, hw5⟩
      · rcases (G_p.lemma_cycles_4_5 hC_d).2 rfl with ⟨wd, _, hwd5, hwd_all⟩ | ⟨M, w'', hMw, _, _, hMw_adj, hM4, hw5⟩
        · have hwc_ne_wd : wc ≠ wd := fun heq => by
            subst heq
            have h6 : ({a, b, U1', U2', c, d} : Finset V).card ≤ G_p.deg wc :=
              card_nbrs_le_deg G_p fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with h | h | h | h | h | h
                · rw [h]; exact hwc_all a (by simp)
                · rw [h]; exact hwc_all b (by simp)
                · rw [h]; exact hwc_all U1' (by simp)
                · rw [h]; exact hwc_all U2' (by simp)
                · rw [h]; exact hwc_all c (by simp)
                · rw [h]; exact hwd_all d (by simp)
            rw [Finset.card_insert_of_notMem (by simp [h_ab, h1_n4.1.symm, h2_n4.1.symm, h_ac, h_ad]),
                Finset.card_insert_of_notMem (by simp [h1_n4.2.1.symm, h2_n4.2.1.symm, h_bc, h_bd]),
                Finset.card_insert_of_notMem (by simp [h12_ne, h1_n4.2.2.1, h1_n4.2.2.2]),
                Finset.card_insert_of_notMem (by simp [h2_n4.2.2.1, h2_n4.2.2.2]),
                Finset.card_pair h_cd] at h6
            omega
          have hwc_opp : wc = oL ∨ wc = oR :=
            G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp h1v h1h
              (G_p.toPlaneTri.adj_symm (hwc_all a (by simp))) (G_p.toPlaneTri.adj_symm (hwc_all b (by simp)))
          have hwd_opp : wd = oL ∨ wd = oR :=
            G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp h1v h1h
              (G_p.toPlaneTri.adj_symm (hwd_all a (by simp))) (G_p.toPlaneTri.adj_symm (hwd_all b (by simp)))
          have hwc_nwd : ¬ G_p.toPlaneTri.adj wc wd := by
            rcases hwc_opp with h1 | h1 <;> rcases hwd_opp with h2 | h2
            · exact absurd (h1.trans h2.symm) hwc_ne_wd
            · rw [h1, h2]; exact hoLR_nadj
            · rw [h1, h2]; exact fun h => hoLR_nadj (G_p.toPlaneTri.adj_symm h)
            · exact absurd (h1.trans h2.symm) hwc_ne_wd
          obtain ⟨Nw, hNw_iff⟩ := exists_nbr_finset G_p wc
          let Sw : Finset V := Nw.filter (fun z => G_p.toPlaneTri.adj wd z)
          have hle3 := (G_p.lemma_common_neighbors hwc_ne_wd hwc_nwd Sw (fun z => by simp [Sw, hNw_iff])).1
          have hsub4 : ({a, b, U1', U2'} : Finset V) ⊆ Sw := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [Sw, Finset.mem_filter, hNw_iff]
            rcases hz with h | h | h | h
            · rw [h]; exact ⟨hwc_all a (by simp), hwd_all a (by simp)⟩
            · rw [h]; exact ⟨hwc_all b (by simp), hwd_all b (by simp)⟩
            · rw [h]; exact ⟨hwc_all U1' (by simp), hwd_all U1' (by simp)⟩
            · rw [h]; exact ⟨hwc_all U2' (by simp), hwd_all U2' (by simp)⟩
          have hc4 := Finset.card_le_card hsub4
          rw [Finset.card_insert_of_notMem (by simp [h_ab, h1_n4.1.symm, h2_n4.1.symm]),
              Finset.card_insert_of_notMem (by simp [h1_n4.2.1.symm, h2_n4.2.1.symm]),
              Finset.card_pair h12_ne] at hc4
          omega
        · exact hkill_M4 hMw hMw_adj hM4 hw5
      · exact hkill_M4 hMw hMw_adj hM4 hw5
    -- Dispatch Case 1 vs Case 2!
    rcases hU1_x with ⟨h1a, h1nb⟩ | ⟨h1b, h1na⟩ <;> rcases hU2_x with ⟨h2a, h2nb⟩ | ⟨h2b, h2na⟩
    · -- Both adjacent to `a` (Case 1)
      obtain ⟨Na, hNa_iff⟩ := exists_nbr_finset G_p a
      let Sac : Finset V := Na.filter (fun w => G_p.toPlaneTri.adj c w)
      have hSac_iff : ∀ w : V, w ∈ Sac ↔ G_p.toPlaneTri.adj a w ∧ G_p.toPlaneTri.adj c w := fun w => by
        simp [Sac, hNa_iff]
      have hU1_in : U1 ∈ Sac := (hSac_iff U1).mpr ⟨G_p.toPlaneTri.adj_symm h1a, hU1_adj.1⟩
      have hU2_in : U2 ∈ Sac := (hSac_iff U2).mpr ⟨G_p.toPlaneTri.adj_symm h2a, hU2_adj.1⟩
      have hcard_ge2 : 2 ≤ Sac.card := by
        have hsub : ({U1, U2} : Finset V) ⊆ Sac := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hU12_ne] at this
      have hcn := G_p.lemma_common_neighbors h_ac hno_ac Sac hSac_iff
      have hcard_ne2 : Sac.card ≠ 2 := fun h2 => by
        obtain ⟨u, hu, v, hv, huv, hadj_uv⟩ := hcn.2.1 h2
        have hsub : Sac ⊆ {U1, U2} := fun w hw => by
          by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h3 : ({w, U1, U2} : Finset V) ⊆ Sac := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hc3 := Finset.card_le_card h3
          rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hU12_ne] at hc3
          omega
        have hu' := hsub hu; have hv' := hsub hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact huv rfl
        · exact hU12_nadj hadj_uv
        · exact hU12_nadj (G_p.toPlaneTri.adj_symm hadj_uv)
        · exact huv rfl
      obtain ⟨u, M, v, hSac_eq, _, _, huv, hM4, huM_adj, hMv_adj, _⟩ := hcn.2.2 (by omega)
      have hM_in : M ∈ Sac := by rw [hSac_eq]; simp
      have hu_in : u ∈ Sac := by rw [hSac_eq]; simp
      have hv_in : v ∈ Sac := by rw [hSac_eq]; simp
      have hMa : G_p.toPlaneTri.adj M a := G_p.toPlaneTri.adj_symm ((hSac_iff M).mp hM_in).1
      have hMc : G_p.toPlaneTri.adj M c := G_p.toPlaneTri.adj_symm ((hSac_iff M).mp hM_in).2
      have hua : G_p.toPlaneTri.adj a u := ((hSac_iff u).mp hu_in).1
      have huc : G_p.toPlaneTri.adj c u := ((hSac_iff u).mp hu_in).2
      have hva : G_p.toPlaneTri.adj a v := ((hSac_iff v).mp hv_in).1
      have hvc : G_p.toPlaneTri.adj c v := ((hSac_iff v).mp hv_in).2
      have hM_only : ∀ w : V, G_p.toPlaneTri.adj M w → w = a ∨ w = c ∨ w = u ∨ w = v := fun w hw => by
        by_contra hno; push Not at hno
        have h5 : ({w, a, c, u, v} : Finset V).card ≤ G_p.deg M :=
          card_nbrs_le_deg G_p fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact hw
            · exact hMa
            · exact hMc
            · exact G_p.toPlaneTri.adj_symm huM_adj
            · exact hMv_adj
        have hu_na : u ≠ a := fun h => by subst h; rcases hua with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        have hu_nc : u ≠ c := fun h => by subst h; rcases huc with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        have hv_na : v ≠ a := fun h => by subst h; rcases hva with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        have hv_nc : v ≠ c := fun h => by subst h; rcases hvc with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]),
            Finset.card_insert_of_notMem (by simp [h_ac, hu_na.symm, hv_na.symm]),
            Finset.card_insert_of_notMem (by simp [hu_nc.symm, hv_nc.symm]),
            Finset.card_pair huv] at h5
        omega
      refine G_p.deg4_disj_two_pos_impossible (by omega) (by omega) h_bd hno_bd hM4 ?_ ?_
      · intro h; rcases hM_only b h with rfl | rfl | rfl | rfl
        · exact h_ab rfl
        · exact h_bc rfl
        · exact hno_bc (G_p.toPlaneTri.adj_symm huc)
        · exact hno_bc (G_p.toPlaneTri.adj_symm hvc)
      · intro h; rcases hM_only d h with rfl | rfl | rfl | rfl
        · exact h_ad rfl
        · exact h_cd rfl
        · exact hno_ad hua
        · exact hno_ad hva
    · -- Opposite: `U₁ ~ a, U₂ ~ b` (Case 2)
      exact hkill_opp hU12_ne hU12_nadj hU1_not4 hU2_not4 hU1_6 hU2_6
        hU1_adj.1 hU1_adj.2 hU2_adj.1 hU2_adj.2 hbf_cdU1 hbf_cdU2 h1a h1nb h2b h2na
    · -- Opposite: `U₂ ~ a, U₁ ~ b` (Case 2 swapped)
      exact hkill_opp hU12_ne.symm (fun h => hU12_nadj (G_p.toPlaneTri.adj_symm h)) hU2_not4 hU1_not4 hU2_6 hU1_6
        hU2_adj.1 hU2_adj.2 hU1_adj.1 hU1_adj.2 hbf_cdU2 hbf_cdU1 h2a h2nb h1b h1na
    · -- Both adjacent to `b` (Case 1)
      obtain ⟨Nb, hNb_iff⟩ := exists_nbr_finset G_p b
      let Sbc : Finset V := Nb.filter (fun w => G_p.toPlaneTri.adj c w)
      have hSbc_iff : ∀ w : V, w ∈ Sbc ↔ G_p.toPlaneTri.adj b w ∧ G_p.toPlaneTri.adj c w := fun w => by
        simp [Sbc, hNb_iff]
      have hU1_in : U1 ∈ Sbc := (hSbc_iff U1).mpr ⟨G_p.toPlaneTri.adj_symm h1b, hU1_adj.1⟩
      have hU2_in : U2 ∈ Sbc := (hSbc_iff U2).mpr ⟨G_p.toPlaneTri.adj_symm h2b, hU2_adj.1⟩
      have hcard_ge2 : 2 ≤ Sbc.card := by
        have hsub : ({U1, U2} : Finset V) ⊆ Sbc := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hU12_ne] at this
      have hcn := G_p.lemma_common_neighbors h_bc hno_bc Sbc hSbc_iff
      have hcard_ne2 : Sbc.card ≠ 2 := fun h2 => by
        obtain ⟨u, hu, v, hv, huv, hadj_uv⟩ := hcn.2.1 h2
        have hsub : Sbc ⊆ {U1, U2} := fun w hw => by
          by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h3 : ({w, U1, U2} : Finset V) ⊆ Sbc := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hc3 := Finset.card_le_card h3
          rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hU12_ne] at hc3
          omega
        have hu' := hsub hu; have hv' := hsub hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact huv rfl
        · exact hU12_nadj hadj_uv
        · exact hU12_nadj (G_p.toPlaneTri.adj_symm hadj_uv)
        · exact huv rfl
      obtain ⟨u, M, v, hSbc_eq, _, _, huv, hM4, huM_adj, hMv_adj, _⟩ := hcn.2.2 (by omega)
      have hM_in : M ∈ Sbc := by rw [hSbc_eq]; simp
      have hu_in : u ∈ Sbc := by rw [hSbc_eq]; simp
      have hv_in : v ∈ Sbc := by rw [hSbc_eq]; simp
      have hMb : G_p.toPlaneTri.adj M b := G_p.toPlaneTri.adj_symm ((hSbc_iff M).mp hM_in).1
      have hMc : G_p.toPlaneTri.adj M c := G_p.toPlaneTri.adj_symm ((hSbc_iff M).mp hM_in).2
      have hub : G_p.toPlaneTri.adj b u := ((hSbc_iff u).mp hu_in).1
      have huc : G_p.toPlaneTri.adj c u := ((hSbc_iff u).mp hu_in).2
      have hvb : G_p.toPlaneTri.adj b v := ((hSbc_iff v).mp hv_in).1
      have hvc : G_p.toPlaneTri.adj c v := ((hSbc_iff v).mp hv_in).2
      have hM_only : ∀ w : V, G_p.toPlaneTri.adj M w → w = b ∨ w = c ∨ w = u ∨ w = v := fun w hw => by
        by_contra hno; push Not at hno
        have h5 : ({w, b, c, u, v} : Finset V).card ≤ G_p.deg M :=
          card_nbrs_le_deg G_p fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl
            · exact hw
            · exact hMb
            · exact hMc
            · exact G_p.toPlaneTri.adj_symm huM_adj
            · exact hMv_adj
        have hu_nb : u ≠ b := fun h => by subst h; rcases hub with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        have hu_nc : u ≠ c := fun h => by subst h; rcases huc with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        have hv_nb : v ≠ b := fun h => by subst h; rcases hvb with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        have hv_nc : v ≠ c := fun h => by subst h; rcases hvc with ⟨e, e1, e2⟩; exact G_p.no_loop e (e1.trans e2.symm)
        rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]),
            Finset.card_insert_of_notMem (by simp [h_bc, hu_nb.symm, hv_nb.symm]),
            Finset.card_insert_of_notMem (by simp [hu_nc.symm, hv_nc.symm]),
            Finset.card_pair huv] at h5
        omega
      refine G_p.deg4_disj_two_pos_impossible (by omega) (by omega) h_ad hno_ad hM4 ?_ ?_
      · intro h; rcases hM_only a h with rfl | rfl | rfl | rfl
        · exact h_ab rfl
        · exact h_ac rfl
        · exact hno_ac (G_p.toPlaneTri.adj_symm huc)
        · exact hno_ac (G_p.toPlaneTri.adj_symm hvc)
      · intro h; rcases hM_only d h with rfl | rfl | rfl | rfl
        · exact h_bd rfl
        · exact h_cd rfl
        · exact hno_bd hub
        · exact hno_bd hvb
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
  have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
  have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
  have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
  have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
  have h_cd : c ≠ d := hn.2.2.1
  rcases G_p.rule_matching hP4_le (by omega) (by omega) (by omega) (by omega)
      h_ab h_ac h_ad h_bc h_bd h_cd hab hcd hno_ac hno_ad hno_bc hno_bd with hc1 | hc2
  · exact hkill_ab_crit hnod hdeg7 hab hcd hno_ac hno_ad hno_bc hno_bd hc1
  · exact hkill_ab_crit (by simp [h_cd, h_ac.symm, h_bc.symm, h_ad.symm, h_bd.symm, h_ab])
      ⟨hdeg7.2.2.1, hdeg7.2.2.2, hdeg7.1, hdeg7.2.1⟩ hcd hab
      (fun h => hno_ac (G_p.toPlaneTri.adj_symm h)) (fun h => hno_bc (G_p.toPlaneTri.adj_symm h))
      (fun h => hno_ad (G_p.toPlaneTri.adj_symm h)) (fun h => hno_bd (G_p.toPlaneTri.adj_symm h)) hc2

end ExcessLarge4TwoK2

end Conjectures.ArxivProblems.TriangularMinusOneAux
