import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceFlip

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Bridge from HomotopyDiskPlane to DefectPlane (HomotopyDiskPlane.toDefectPlane),
plus forest-cut and two-slit holonomy helpers for Sections 5–8 of
G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

namespace HomotopyDiskPlane

variable {D V : Type*}

private lemma dart_get_eq {α : Type*} {L : List α} {i j : ℕ} {hi : i < L.length} {hj : j < L.length}
    (h : i = j) : L[i]'hi = L[j]'hj := by subst h; rfl

private lemma dualWalkValid_mono {T : DartTri D V} {S₁ C₁ S₂ C₂ : Finset D}
    (hS : S₁ ⊆ S₂) (hC : C₁ ⊆ C₂) {d : D} {w : List DartStep}
    (hv : DualWalkValid T S₁ C₁ d w) : DualWalkValid T S₂ C₂ d w := by
  induction w generalizing d with
  | nil => exact hS hv
  | cons s ss ih =>
    cases s with
    | nextF => exact ⟨hS hv.1, ih hv.2⟩
    | prevF => exact ⟨hS hv.1, ih hv.2⟩
    | twin  => exact ⟨hC hv.1, ih hv.2⟩

private lemma walkDevFrame_dir_indep (p₁ p₂ : Eis) (k : Fin 6) (w : List DartStep) :
    (walkDevFrame (p₁, k) w).2 = (walkDevFrame (p₂, k) w).2 := by
  induction w generalizing p₁ p₂ k with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp only [walkDevFrame, stepNextF, stepTwin] <;> exact ih _ _ _

private lemma dir_walkDart_eq {T : DartTri D V} {S C : Finset D} {dir : D → Fin 6}
    (hSnf : ∀ d ∈ S, T.nextF d ∈ S)
    (hdir_nf : ∀ d ∈ S, dir (T.nextF d) = dir d + 2)
    (hdir_tw : ∀ d ∈ C, dir (T.twin d) = dir d + 3)
    {d : D} {w : List DartStep} (hv : DualWalkValid T S C d w) :
    dir (walkDart T d w) = (walkDevFrame ((0, 0), dir d) w).2 := by
  induction w generalizing d with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | nextF =>
      simp only [walkDart, stepDart, walkDevFrame, stepNextF]
      rw [ih hv.2, hdir_nf d hv.1]
      exact walkDevFrame_dir_indep _ _ _ ss
    | prevF =>
      simp only [walkDart, stepDart, walkDevFrame, stepNextF]
      rw [ih hv.2]
      have hpf : dir (T.prevF d) = dir d + 2 + 2 := by
        unfold DartTri.prevF; rw [hdir_nf _ (hSnf d hv.1), hdir_nf d hv.1]
      rw [hpf]
      exact walkDevFrame_dir_indep _ _ _ ss
    | twin =>
      simp only [walkDart, stepDart, walkDevFrame, stepTwin]
      rw [ih hv.2, hdir_tw d hv.1]
      exact walkDevFrame_dir_indep _ _ _ ss

/-! ### Helper lemmas for deriving `DefectPlane` from `HomotopyDiskPlane` -/

/-- Any simple vertex-disjoint dart path `slit` (with `∀ e ∈ slit, T.vert e ≠ A`,
`T.head (slit.getLast) = A`) generates an acyclic `twin`-closed cut `Cut`. -/
private lemma simple_path_isForest {T : DartTri D V} {slit : List D} (hne : slit ≠ [])
    (hnodup : (slit.map T.vert).Nodup)
    (hnoA : ∀ e ∈ slit, T.vert e ≠ T.head (slit.getLast hne))
    (hchain : ∀ i : Fin (slit.length - 1),
      T.head (slit[i.val]'(by omega)) = T.vert (slit[i.val + 1]'(by omega))) :
    IsForestDarts T (slit.toFinset ∪ slit.toFinset.image T.twin) := by
  set Cut := slit.toFinset ∪ slit.toFinset.image T.twin
  set A := T.head (slit.getLast hne)
  -- Vertex index function `idx : V → ℕ`: `T.vert slit[i] ↦ i`, `A ↦ slit.length`!
  have hvert_get : ∀ i : Fin slit.length, T.vert slit[i] ≠ A :=
    fun i => hnoA slit[i] (List.getElem_mem _)
  have hvert_inj : ∀ i j : Fin slit.length, T.vert slit[i] = T.vert slit[j] → i = j := by
    intro i j heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have h2 : (⟨i.val, by simp⟩ : Fin (slit.map T.vert).length) =
              ⟨j.val, by simp⟩ := hinj (by simpa using heq)
    have h2v := congrArg Fin.val h2
    exact Fin.ext h2v
  let vtx : ℕ → V := fun k =>
    if hk : k < slit.length then T.vert (slit[k]'hk) else A
  have hvtx_inj : ∀ a b : ℕ, a ≤ slit.length → b ≤ slit.length → vtx a = vtx b → a = b := by
    intro a b ha hb heq
    dsimp only [vtx] at heq
    by_cases h1 : a < slit.length <;> by_cases h2 : b < slit.length
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Fin.val (hvert_inj ⟨a, h1⟩ ⟨b, h2⟩ heq)
    · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd heq (hvert_get ⟨a, h1⟩)
    · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd heq.symm (hvert_get ⟨b, h2⟩)
    · omega
  have hhead_slit : ∀ k : ℕ, (hk : k < slit.length) → T.head (slit[k]'hk) = vtx (k + 1) := by
    intro k hk
    by_cases hlast : k + 1 < slit.length
    · dsimp only [vtx]; simp only [hlast, ↓reduceDIte]; exact hchain ⟨k, by omega⟩
    · have heq : k = slit.length - 1 := by omega
      dsimp only [vtx]; simp only [hlast, ↓reduceDIte]
      rw [show slit[k]'hk = slit.getLast hne by rw [List.getLast_eq_getElem]; congr 1]
  -- Every dart in `Cut` is EITHER `slit[k]` (`vtx k → vtx (k+1)`) OR `T.twin slit[k]` (`vtx (k+1) → vtx k`)!
  -- And `slit[k]` vs `T.twin slit[k']` have DIFFERENT `(vert, head)` pairs!
  have hcut_step : ∀ d ∈ Cut, ∃ (k : ℕ) (hk : k < slit.length),
      ((T.vert d = vtx k ∧ T.head d = vtx (k + 1) ∧ d = slit[k]'hk) ∨
       (T.vert d = vtx (k + 1) ∧ T.head d = vtx k ∧ d = T.twin (slit[k]'hk))) := by
    intro d hd
    rcases Finset.mem_union.mp hd with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
      exact ⟨k, hk, Or.inl ⟨by dsimp only [vtx]; simp only [hk, ↓reduceDIte], hhead_slit k hk, rfl⟩⟩
    · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      refine ⟨k, hk, Or.inr ⟨hhead_slit k hk, ?_, rfl⟩⟩
      unfold DartTri.head; rw [T.twin_invol]; dsimp only [vtx]; simp only [hk, ↓reduceDIte]
  -- Now rule out any nonempty non-backtracking closed cycle `L` in `Cut`!
  intro L hLne hLin hLch hLnb
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  -- Assign each `i < L.length` its vertex index `idx i ≤ slit.length` with `vtx (idx i) = T.vert L[i]`!
  have hidx_ex : ∀ i : Fin L.length, ∃ m ≤ slit.length, vtx m = T.vert L[i] := by
    intro i
    obtain ⟨k, hk, h | h⟩ := hcut_step L[i] (hLin _ (List.getElem_mem _))
    · exact ⟨k, by omega, h.1.symm⟩
    · exact ⟨k + 1, by omega, h.1.symm⟩
  let idx : Fin L.length → ℕ := fun i => (hidx_ex i).choose
  have hidx_le : ∀ i, idx i ≤ slit.length := fun i => (hidx_ex i).choose_spec.1
  have hidx_vtx : ∀ i, vtx (idx i) = T.vert L[i] := fun i => (hidx_ex i).choose_spec.2
  -- For every `i`, `idx ((i+1) % L.length) = idx i + 1` or `idx i = idx ((i+1) % L.length) + 1`,
  -- and non-backtracking forbids reversing direction at any vertex!
  -- Specifically: maximize `idx` over `Fin L.length`! At a maximizer `i*`, BOTH neighbors have `idx ≤ idx i*`,
  -- so the incoming edge into `i*` MUST be `slit[idx i* - 1]` and the outgoing edge from `i*` MUST be `T.twin slit[idx i* - 1]` — BACKTRACKING!!
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L.length)) idx
    ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
  let iprev : Fin L.length := ⟨(imax.val + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
  have hnext_iprev : (iprev.val + 1) % L.length = imax.val := by
    dsimp only [iprev]
    have hlt := imax.isLt
    by_cases h0 : imax.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length),
          Nat.sub_add_cancel (by omega : 1 ≤ L.length), Nat.mod_self]
    · rw [show imax.val + L.length - 1 = (imax.val - 1) + L.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : imax.val - 1 < L.length),
          Nat.sub_add_cancel (by omega : 1 ≤ imax.val), Nat.mod_eq_of_lt hlt]
  let inext : Fin L.length := ⟨(imax.val + 1) % L.length, Nat.mod_lt _ hLpos⟩
  have hle_prev : idx iprev ≤ idx imax := himax iprev (Finset.mem_univ _)
  have hle_next : idx inext ≤ idx imax := himax inext (Finset.mem_univ _)
  -- Analyze incoming dart `L[iprev]` (`vtx (idx iprev) → vtx (idx imax)`):
  obtain ⟨k₁, hk₁, hc₁⟩ := hcut_step L[iprev] (hLin _ (List.getElem_mem _))
  have hhd_iprev : T.head L[iprev] = vtx (idx imax) := by
    rw [hidx_vtx imax]
    have := hLch iprev
    rwa [show L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ _) = L[imax] from dart_get_eq hnext_iprev] at this
  have hprev_eq : idx iprev + 1 = idx imax ∧ k₁ = idx imax - 1 ∧ L[iprev] = slit[k₁]'hk₁ := by
    rcases hc₁ with ⟨hv1, hh1, hd1⟩ | ⟨hv1, hh1, hd1⟩
    · have h1 := hvtx_inj (idx iprev) k₁ (hidx_le iprev) (by omega) ((hidx_vtx iprev).trans hv1)
      have h2 := hvtx_inj (idx imax) (k₁ + 1) (hidx_le imax) (by omega) (hhd_iprev.symm.trans hh1)
      exact ⟨by omega, by omega, hd1⟩
    · have h1 := hvtx_inj (idx iprev) (k₁ + 1) (hidx_le iprev) (by omega) ((hidx_vtx iprev).trans hv1)
      have h2 := hvtx_inj (idx imax) k₁ (hidx_le imax) (by omega) (hhd_iprev.symm.trans hh1)
      omega
  -- Analyze outgoing dart `L[imax]` (`vtx (idx imax) → vtx (idx inext)`):
  obtain ⟨k₂, hk₂, hc₂⟩ := hcut_step L[imax] (hLin _ (List.getElem_mem _))
  have hhd_imax : T.head L[imax] = vtx (idx inext) := by
    rw [hidx_vtx inext]; exact hLch imax
  have hnext_eq : k₂ = idx imax - 1 ∧ L[imax] = T.twin (slit[k₂]'hk₂) := by
    rcases hc₂ with ⟨hv2, hh2, hd2⟩ | ⟨hv2, hh2, hd2⟩
    · have h1 := hvtx_inj (idx imax) k₂ (hidx_le imax) (by omega) ((hidx_vtx imax).trans hv2)
      have h2 := hvtx_inj (idx inext) (k₂ + 1) (hidx_le inext) (by omega) (hhd_imax.symm.trans hh2)
      omega
    · have h1 := hvtx_inj (idx imax) (k₂ + 1) (hidx_le imax) (by omega) ((hidx_vtx imax).trans hv2)
      have h2 := hvtx_inj (idx inext) k₂ (hidx_le inext) (by omega) (hhd_imax.symm.trans hh2)
      exact ⟨by omega, hd2⟩
  -- Hence `L[imax] = T.twin L[iprev]`, contradicting non-backtracking `hLnb iprev`!
  have hbt : L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ hLpos) = T.twin L[iprev] := by
    rw [show L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ hLpos) = L[imax] from dart_get_eq hnext_iprev,
        hnext_eq.2, hprev_eq.2.2]
    congr 1; exact dart_get_eq (hnext_eq.1.trans hprev_eq.2.1.symm)
  exact hLnb iprev hbt

/-- Stepping `rotVInv` (`d ↦ T.nextF (T.twin d)`) across `r` uncut darts preserves `.1` and
subtracts `r` from `.2`! -/
private lemma frame_rotVInv_iter {T : DartTri D V} {S C : Finset D}
    {frame : D → DevFrame}
    (hnf : ∀ d ∈ S, frame (T.nextF d) = stepNextF (frame d))
    (htw : ∀ d ∈ C, frame (T.twin d) = stepTwin (frame d))
    (hC_sub : C ⊆ S) (hC_tw : ∀ d ∈ C, T.twin d ∈ C)
    (d : D) :
    ∀ r : ℕ, (∀ m < r, T.rotVInv^[m] d ∈ C) →
      (frame (T.rotVInv^[r] d)).1 = (frame d).1 ∧
      (frame (T.rotVInv^[r] d)).2 = (frame d).2 - Fin.ofNat 6 r := by
  intro r
  induction r with
  | zero => intro _; exact ⟨rfl, by simp⟩
  | succ r ih =>
    intro hr
    have hprev := ih (fun m hm => hr m (by omega))
    have hrc : T.rotVInv^[r] d ∈ C := hr r (by omega)
    rw [Function.iterate_succ_apply']
    dsimp only [DartTri.rotVInv]
    rw [hnf _ (hC_sub (hC_tw _ hrc)), htw _ hrc]
    rcases hfr : frame (T.rotVInv^[r] d) with ⟨p, k⟩
    have hp : p = (frame d).1 := by rw [← hprev.1, hfr]
    have hk : k = (frame d).2 - Fin.ofNat 6 r := by rw [← hprev.2, hfr]
    have hstep : stepNextF (stepTwin (p, k)) = (p, k - 1) := by
      unfold stepNextF stepTwin; dsimp only
      refine Prod.ext ?_ ?_
      · rw [eAdd_assoc, unitVec_opp, eAdd_zero]
      · dsimp only; fin_cases k <;> decide
    rw [hstep, hp, hk]
    refine ⟨rfl, ?_⟩
    have hnat : Fin.ofNat 6 (r + 1) = Fin.ofNat 6 r + 1 := by
      ext; simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]; omega
    rw [hnat, sub_add_eq_sub_sub]

set_option maxHeartbeats 800000 in
/-- **Master Bridge (`HomotopyDiskPlane.toDefectPlane`)**: every `HomotopyDiskPlane` canonically
yields a full `DefectPlane` (proving `(A)`, `(B)`, `(D)`, and `(C)` directly from primal `H¹ = 0`!). -/
def toDefectPlane (G : HomotopyDiskPlane D V) : DefectPlane D V where
  toPlaneTri := G.toPlaneTri
  large_disk := fun F₀ => by
    obtain ⟨R, DiskD, bdryFrame, d_bd, hR2, hF0sub, hD_nf, hsupp, _, hcard, hH1, hD_conn,
      hreach, hd_bd, hbdry_cyc, hbdry_conn, hbdry_deg6, hint_full, hbdry_sum, hbdry_vec0,
      hcollar⟩ := G.large_disk_h1 F₀
    set T := G.T
    set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
    set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
    set V_bd := B.image T.vert
    set Collar := DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd)
    set C_col := C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)
    have hsupp_in_int : ∀ v ∈ G.suppV, v ∈ C_all.image T.head := by
      intro v hv
      obtain ⟨d, hd⟩ := G.exists_dart v
      have ⟨h1, h2⟩ := hsupp d (hd.symm ▸ hv)
      refine Finset.mem_image.mpr ⟨T.twin d, Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩, ?_⟩
      unfold DartTri.head; rw [T.twin_invol]; exact hd
    -- Shared helper: any flat `(dir, pos)` anchored at `d_bd` matches `bdryFrame` on all `B`!
    have hmatch_bdry : ∀ (S C : Finset D) (frame : D → DevFrame),
        Collar ⊆ S → C_col ⊆ C →
        (∀ d ∈ S, T.nextF d ∈ S) →
        (∀ d ∈ S, frame (T.nextF d) = stepNextF (frame d)) →
        (∀ d ∈ C, frame (T.twin d) = stepTwin (frame d)) →
        frame d_bd = bdryFrame d_bd →
        ∀ d ∈ B, frame d = bdryFrame d := by
      intro S C frame hColS hCcolC hSnf hnf htw h0 d hd
      obtain ⟨w, hv, he, hfr⟩ := hcollar d hd
      have hvS : DualWalkValid T S C d_bd w := dualWalkValid_mono hColS hCcolC hv
      have h1 := frame_walkDart_eq hSnf hnf htw hvS
      rw [he, h0, hfr] at h1; exact h1
    -- Shared helper: `hint_full` in `build_dir_of_primal_H1` format!
    have hint_full_dir : ∀ v ∈ C_all.image T.head,
        (∀ d ∈ DiskD, T.twin d ∉ DiskD → T.vert d ≠ v ∧ T.head d ≠ v) →
        ∀ d : D, T.head d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
      intro v hv hnot
      refine hint_full v hv ?_
      intro hvbd; rcases Finset.mem_image.mp hvbd with ⟨x, hxB, rfl⟩
      have ⟨hxD, hxtw⟩ := Finset.mem_filter.mp hxB
      exact (hnot x hxD hxtw).1 rfl
    refine ⟨R, DiskD, bdryFrame, hR2, hF0sub, hD_nf, hsupp, hcard, hbdry_sum, hreach, ?_, ?_, ?_⟩
    · -- **(B) Exterior annulus development (`DiskD \ K`)**:
      intro K hKsub hKnf hKint hKvconn hKnohole hKexc
      set S := DiskD \ K
      set C := C_all.filter (fun d => d ∈ S ∧ T.twin d ∈ S)
      have hS_sub : S ⊆ DiskD := Finset.sdiff_subset
      have hS_nf : ∀ d ∈ S, T.nextF d ∈ S := by
        intro d hd; have ⟨hdD, hdK⟩ := Finset.mem_sdiff.mp hd
        refine Finset.mem_sdiff.mpr ⟨hD_nf d hdD, fun h => hdK ?_⟩
        have := hKnf _ (hKnf _ h); rwa [T.nextF_cube] at this
      have hC_sub : C ⊆ S := fun d hd => (Finset.mem_filter.mp hd).2.1
      have hC_tw : ∀ d ∈ C, T.twin d ∈ C := by
        intro d hd; have ⟨hdC, hdS, htwS⟩ := Finset.mem_filter.mp hd
        have ⟨hdD, htwD⟩ := Finset.mem_filter.mp hdC
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htwD, by rw [T.twin_invol]; exact hdD⟩,
          htwS, by rw [T.twin_invol]; exact hdS⟩
      have hC_int : ∀ d ∈ C, T.twin d ∈ DiskD := fun d hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
      have hK_disj_Collar : Disjoint K Collar := by
        rw [Finset.disjoint_left]; intro d hdK hdCol
        have hV := (Finset.mem_filter.mp hdCol).2
        have hnotV : ∀ x ∈ K, T.vert x ∉ V_bd := fun x hx hv => by
          rcases Finset.mem_image.mp hv with ⟨y, hyB, hyv⟩
          exact (Finset.mem_filter.mp hyB).2 (hKint x hx y hyv).2
        rcases hV with h | h | h
        · exact hnotV d hdK h
        · exact hnotV (T.nextF d) (hKnf d hdK) ((T.vert_nextF d).symm ▸ h)
        · exact hnotV (T.prevF d) (hKnf _ (hKnf d hdK)) h
      have hColS : Collar ⊆ S := fun d hd =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hd).1, Finset.disjoint_right.mp hK_disj_Collar hd⟩
      have hCcolC : C_col ⊆ C := by
        intro d hd
        have ⟨hdC, hdV⟩ := Finset.mem_filter.mp hd
        have ⟨hdD, htwD⟩ := Finset.mem_filter.mp hdC
        have hdCol : d ∈ Collar := Finset.mem_filter.mpr ⟨hdD, by rcases hdV with h | h <;> tauto⟩
        have htwCol : T.twin d ∈ Collar := by
          refine Finset.mem_filter.mpr ⟨htwD, ?_⟩
          have hv1 : T.vert (T.twin d) = T.head d := rfl
          have hh1 : T.head (T.twin d) = T.vert d := by unfold DartTri.head; rw [T.twin_invol]
          rw [hv1, hh1]; rcases hdV with h | h <;> tauto
        exact Finset.mem_filter.mpr ⟨hdC, hColS hdCol, hColS htwCol⟩
      have hd_bd_S : d_bd ∈ S := hColS (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd_bd).1,
        Or.inl (Finset.mem_image_of_mem _ hd_bd)⟩)
      -- Every dart in `S` is dual-reachable from `d_bd` in `(S, C)` via `hKnohole`!
      have hS_reach : ∀ d ∈ S, DualReach T S C d_bd d := by
        set U := S.filter (fun d => ¬ DualReach T S C d_bd d)
        have hU0 : U = ∅ := by
          refine hKnohole U (Finset.filter_subset _ _) ?_ ?_ ?_
          · intro d hd
            have ⟨hdS, hnr⟩ := Finset.mem_filter.mp hd
            refine Finset.mem_filter.mpr ⟨hS_nf d hdS, fun hr => hnr ?_⟩
            obtain ⟨w, hv, he⟩ := hr
            refine ⟨w ++ [.prevF], dualWalkValid_append hv (by rw [he]; exact ⟨hS_nf d hdS, by rw [T.prevF_nextF]; exact hdS⟩),
              by rw [walkDart_append, he]; exact T.prevF_nextF d⟩
          · intro d hd
            have ⟨hdS, hnr⟩ := Finset.mem_filter.mp hd
            by_contra htw
            have hdB : d ∈ B := Finset.mem_filter.mpr ⟨hS_sub hdS, htw⟩
            obtain ⟨w, hv, he, _⟩ := hcollar d hdB
            exact hnr ⟨w, dualWalkValid_mono hColS hCcolC hv, he⟩
          · intro d hd htwK
            have ⟨hdS, hnr⟩ := Finset.mem_filter.mp hd
            have htwD : T.twin d ∈ DiskD := by
              by_contra htw
              have hdB : d ∈ B := Finset.mem_filter.mpr ⟨hS_sub hdS, htw⟩
              obtain ⟨w, hv, he, _⟩ := hcollar d hdB
              exact hnr ⟨w, dualWalkValid_mono hColS hCcolC hv, he⟩
            have htwS : T.twin d ∈ S := Finset.mem_sdiff.mpr ⟨htwD, htwK⟩
            have hdC : d ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS_sub hdS, htwD⟩, hdS, htwS⟩
            refine Finset.mem_filter.mpr ⟨htwS, fun hr => hnr ?_⟩
            obtain ⟨w, hv, he⟩ := hr
            exact ⟨w ++ [.twin], dualWalkValid_append hv (by rw [he]; exact ⟨hC_tw d hdC, by rw [T.twin_invol]; exact hdS⟩),
              by rw [walkDart_append, he]; exact T.twin_invol d⟩
        intro d hd; by_contra hnr
        exact Finset.notMem_empty d (hU0 ▸ Finset.mem_filter.mpr ⟨hd, hnr⟩)
      -- Step 1: build `dir` via `build_dir_of_primal_H1`:
      obtain ⟨dir, hdir0, hdir_nf_r, hdir_tw_r⟩ := build_dir_of_primal_H1 G.toPlaneTri DiskD S C
        hD_nf hS_sub hS_nf hC_sub hC_tw hC_int hH1
        (fun α hα => by
          obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => hα d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
          exact ⟨c₀, fun d hd htw => hc₀ d (Finset.mem_filter.mpr ⟨hd, htw⟩)⟩)
        (fun d hd htw => hbdry_deg6 d (Finset.mem_filter.mpr ⟨hd, htw⟩))
        hint_full_dir
        (fun α _ hα_out => by
          have hαK : ∀ d ∈ K, α (T.head d) = α (T.vert d) := fun d hdK =>
            hα_out d (hKsub hdK) (fun hdC => (Finset.mem_sdiff.mp (hC_sub hdC)).2 hdK)
          obtain ⟨c₁, hc₁⟩ := hKvconn α hαK
          have hsum_eq : ∑ v ∈ C_all.image T.head, α v • ((G.defc v : ℤ) : ZMod 6) =
              ∑ v ∈ C_all.image T.head, c₁ • ((G.defc v : ℤ) : ZMod 6) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases h6 : G.deg v = 6
            · simp [PlaneTri.defc, h6]
            · obtain ⟨d, hdK, rfl⟩ := hKexc v h6
              rw [hc₁ d hdK]
          rw [hsum_eq, ← Finset.smul_sum]
          have hzero : ∑ v ∈ C_all.image T.head, ((G.defc v : ℤ) : ZMod 6) = 0 := by
            rw [← Int.cast_sum]
            have hsub : G.suppV ⊆ C_all.image T.head := hsupp_in_int
            have hsum_int : ∑ v ∈ C_all.image T.head, G.defc v = 0 := by
              rw [← Finset.sum_subset hsub (fun v _ hv => G.defc_eq_zero_of_notMem hv)]
              exact G.sum_defc_zero
            rw [hsum_int]; simp
          rw [hzero, smul_zero])
        d_bd hd_bd_S (bdryFrame d_bd).2
      have hdir_nf : ∀ d ∈ S, dir (T.nextF d) = dir d + 2 := fun d hd => hdir_nf_r d (hS_reach d hd) hd
      have hdir_tw : ∀ d ∈ C, dir (T.twin d) = dir d + 3 := fun d hd => hdir_tw_r d (hS_reach d (hC_sub hd)) hd
      -- Check `dir d = (bdryFrame d).2` on `B` along the collar walk!
      have hdir_bdry : ∀ d ∈ B, dir d = (bdryFrame d).2 := by
        intro d hd
        obtain ⟨w, hv, he, hfr⟩ := hcollar d hd
        have h1 := dir_walkDart_eq hS_nf hdir_nf hdir_tw (dualWalkValid_mono hColS hCcolC hv)
        rw [he, hdir0] at h1
        rw [h1, walkDevFrame_dir_indep (0, 0) (bdryFrame d_bd).1 (bdryFrame d_bd).2 w, hfr]
      -- Step 2: build `pos` via `build_pos_of_primal_H1`:
      obtain ⟨pos, hpos0, hpos_nf_r, hpos_tw_r⟩ := build_pos_of_primal_H1 G.toPlaneTri DiskD S C dir
        hD_nf hS_sub hS_nf hC_sub hC_tw hC_int hH1
        (fun α hα => by
          obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => hα d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
          exact ⟨c₀, fun d hd htw => hc₀ d (Finset.mem_filter.mpr ⟨hd, htw⟩)⟩)
        (fun d hd htw => hbdry_cyc d (Finset.mem_filter.mpr ⟨hd, htw⟩))
        (fun d hd htw hhead => hCcolC (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd, htw⟩, Or.inr hhead⟩))
        hdir_nf
        (fun d hd hhead => hColS (Finset.mem_filter.mpr ⟨hd, Or.inr (Or.inl hhead)⟩))
        hdir_tw
        (by rw [Finset.sum_congr rfl fun d hd => by rw [hdir_bdry d hd]]; exact hbdry_vec0)
        hint_full
        (fun α _ hα_out => by
          have hαK : ∀ d ∈ K, α (T.head d) = α (T.vert d) := fun d hdK =>
            hα_out d (hKsub hdK) (fun hdC => (Finset.mem_sdiff.mp (hC_sub hdC)).2 hdK)
          obtain ⟨c₁, hc₁⟩ := hKvconn α hαK
          refine ⟨c₁, fun v _ _ ⟨d, hdD, htwD, hhd, hdnotC⟩ => ?_⟩
          have hmemK : d ∈ K ∨ T.twin d ∈ K := by
            by_contra hnot; push Not at hnot
            exact hdnotC (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdD, htwD⟩,
              Finset.mem_sdiff.mpr ⟨hdD, hnot.1⟩, Finset.mem_sdiff.mpr ⟨htwD, hnot.2⟩⟩)
          rcases hmemK with hdK | htwK
          · rw [← hhd, hαK d hdK, hc₁ d hdK]
          · rw [← hhd]; exact hc₁ (T.twin d) htwK)
        d_bd hd_bd_S (bdryFrame d_bd).1
      let frame : D → DevFrame := fun d => (pos d, dir d)
      have hfr_nf : ∀ d ∈ S, frame (T.nextF d) = stepNextF (frame d) := fun d hd =>
        Prod.ext (hpos_nf_r d (hS_reach d hd) hd) (hdir_nf d hd)
      have hfr_tw : ∀ d ∈ C, frame (T.twin d) = stepTwin (frame d) := fun d hd =>
        Prod.ext (hpos_tw_r d (hS_reach d (hC_sub hd)) hd) (hdir_tw d hd)
      refine ⟨frame, hfr_nf, fun d hd htw => hfr_tw d (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hS_sub hd, hS_sub htw⟩, hd, htw⟩), ?_⟩
      intro d hd htw
      exact hmatch_bdry S C frame hColS hCcolC hS_nf hfr_nf hfr_tw
        (Prod.ext hpos0 hdir0) d (Finset.mem_filter.mpr ⟨hd, htw⟩)
    · -- **(D) Dual connectivity of `DiskD`**:
      intro U hUsub hUnf hUint hUtw
      by_contra hne
      obtain ⟨u, huU⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨w, hv, he⟩ := hD_conn u (hUsub huU) d_bd (Finset.mem_filter.mp hd_bd).1
      have hd_bd_U : d_bd ∈ U := by
        rw [← he]
        clear he
        induction w generalizing u with
        | nil => exact huU
        | cons s ss ih =>
          cases s with
          | nextF => exact ih (T.nextF u) (hUnf u huU) hv.2
          | prevF => exact ih (T.prevF u) (hUnf _ (hUnf u huU)) hv.2
          | twin  => exact ih (T.twin u) (hUtw u huU) hv.2
      exact (Finset.mem_filter.mp hd_bd).2 (hUint d_bd hd_bd_U)
    · -- **(C) Single-slit development**:
      intro X A slit hne hXA honly hslit_int hnodup hnoA hhd hlt hchain
      set Cut := slit.toFinset ∪ slit.toFinset.image T.twin
      set C := C_all \ Cut
      have hCut_tw : ∀ d ∈ Cut, T.twin d ∈ Cut := by
        intro d hd; rcases Finset.mem_union.mp hd with h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
        · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
          rw [T.twin_invol]; exact Finset.mem_union_left _ he
      have hC_sub : C ⊆ DiskD := fun d hd => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1
      have hC_tw : ∀ d ∈ C, T.twin d ∈ C := by
        intro d hd; have ⟨hdC, hdCut⟩ := Finset.mem_sdiff.mp hd
        have ⟨hdD, htwD⟩ := Finset.mem_filter.mp hdC
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨htwD, by rw [T.twin_invol]; exact hdD⟩,
          fun h => hdCut (by have := hCut_tw _ h; rwa [T.twin_invol] at this)⟩
      have hC_int : ∀ d ∈ C, T.twin d ∈ DiskD := fun d hd => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
      have hCcolC : C_col ⊆ C := by
        intro d hd
        have ⟨hdC, hdV⟩ := Finset.mem_filter.mp hd
        refine Finset.mem_sdiff.mpr ⟨hdC, fun hdCut => ?_⟩
        have hnotV : ∀ e ∈ slit, T.vert e ∉ V_bd ∧ T.head e ∉ V_bd := by
          intro e he
          have ⟨_, _, h1, h2⟩ := hslit_int e he
          exact ⟨fun hv => by rcases Finset.mem_image.mp hv with ⟨y, hyB, hyv⟩; exact (Finset.mem_filter.mp hyB).2 (h1 y hyv).2,
                 fun hv => by rcases Finset.mem_image.mp hv with ⟨y, hyB, hyv⟩; exact (Finset.mem_filter.mp hyB).2 (h2 y hyv).2⟩
        rcases Finset.mem_union.mp hdCut with h1 | h2
        · have hn := hnotV d (List.mem_toFinset.mp h1)
          rcases hdV with h | h <;> [exact hn.1 h; exact hn.2 h]
        · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
          have hn := hnotV e (List.mem_toFinset.mp he)
          have hv1 : T.vert (T.twin e) = T.head e := rfl
          have hh1 : T.head (T.twin e) = T.vert e := by unfold DartTri.head; rw [T.twin_invol]
          rw [hv1, hh1] at hdV
          rcases hdV with h | h <;> [exact hn.2 h; exact hn.1 h]
      have hColS : Collar ⊆ DiskD := Finset.filter_subset _ _
      have hd_bd_D : d_bd ∈ DiskD := (Finset.mem_filter.mp hd_bd).1
      -- Dual connectivity of `(DiskD, C)` via `dual_connected_of_forest_cut`!
      have hforest : IsForestDarts T Cut :=
        simple_path_isForest hne hnodup (hlt.symm ▸ hnoA) hchain
      have hD_reach : ∀ d ∈ DiskD, DualReach T DiskD C d_bd d :=
        dual_connected_of_forest_cut G.toPlaneTri DiskD Cut hD_nf hCut_tw hD_conn hforest d_bd hd_bd_D
          (fun d hd htw => by
            obtain ⟨w, hv, he, _⟩ := hcollar d (Finset.mem_filter.mpr ⟨hd, htw⟩)
            exact ⟨w, dualWalkValid_mono hColS hCcolC hv, he⟩)
      -- Helper: any `α : V → ℤ` constant along `DiskD \ C` is constant along ALL vertices of `slit`!
      have hslit_const : ∀ α : V → ℤ, (∀ d ∈ DiskD, d ∉ C → α (T.head d) = α (T.vert d)) →
          (∀ e ∈ slit, α (T.vert e) = α X ∧ α (T.head e) = α X) ∧ α A = α X := by
        intro α hα
        have hstep : ∀ k : ℕ, (hk : k < slit.length) → α (T.vert (slit[k]'hk)) = α X := by
          intro k
          induction k with
          | zero => intro hk; rw [← List.head_eq_getElem_zero hne, hhd]
          | succ k ih =>
            intro hk
            have hk' : k < slit.length := by omega
            have h1 := ih hk'
            have h2 := hchain ⟨k, by omega⟩
            have h3 : α (T.head (slit[k]'hk')) = α (T.vert (slit[k]'hk')) :=
              hα (slit[k]'hk') (hslit_int _ (List.getElem_mem _)).1
                (fun hC => (Finset.mem_sdiff.mp hC).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _))))
            rw [← h2, h3, h1]
        have hAll : ∀ e ∈ slit, α (T.vert e) = α X ∧ α (T.head e) = α X := by
          intro e he
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
          have h1 := hstep k hk
          have h2 : α (T.head (slit[k]'hk)) = α (T.vert (slit[k]'hk)) :=
            hα (slit[k]'hk) (hslit_int _ he).1
              (fun hC => (Finset.mem_sdiff.mp hC).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))
          exact ⟨h1, h2.trans h1⟩
        exact ⟨hAll, hlt ▸ (hAll (slit.getLast hne) (List.getLast_mem hne)).2⟩
      -- Step 1: build `dir` via `build_dir_of_primal_H1`:
      obtain ⟨dir, hdir0, hdir_nf_r, hdir_tw_r⟩ := build_dir_of_primal_H1 G.toPlaneTri DiskD DiskD C
        hD_nf Finset.Subset.rfl hD_nf hC_sub hC_tw hC_int hH1
        (fun α hα => by
          obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => hα d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
          exact ⟨c₀, fun d hd htw => hc₀ d (Finset.mem_filter.mpr ⟨hd, htw⟩)⟩)
        (fun d hd htw => hbdry_deg6 d (Finset.mem_filter.mpr ⟨hd, htw⟩))
        hint_full_dir
        (fun α _ hα_out => by
          have ⟨_, hAX⟩ := hslit_const α hα_out
          have hsum_eq : ∑ v ∈ C_all.image T.head, α v • ((G.defc v : ℤ) : ZMod 6) =
              ∑ v ∈ C_all.image T.head, α X • ((G.defc v : ℤ) : ZMod 6) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hvX : v = X
            · rw [hvX]
            · by_cases hvA : v = A
              · rw [hvA, hAX]
              · simp [PlaneTri.defc, honly v hvX hvA]
          rw [hsum_eq, ← Finset.smul_sum]
          have hzero : ∑ v ∈ C_all.image T.head, ((G.defc v : ℤ) : ZMod 6) = 0 := by
            rw [← Int.cast_sum]
            have hsum_int : ∑ v ∈ C_all.image T.head, G.defc v = 0 := by
              rw [← Finset.sum_subset hsupp_in_int (fun v _ hv => G.defc_eq_zero_of_notMem hv)]
              exact G.sum_defc_zero
            rw [hsum_int]; simp
          rw [hzero, smul_zero])
        d_bd hd_bd_D (bdryFrame d_bd).2
      have hdir_nf : ∀ d ∈ DiskD, dir (T.nextF d) = dir d + 2 := fun d hd => hdir_nf_r d (hD_reach d hd) hd
      have hdir_tw : ∀ d ∈ C, dir (T.twin d) = dir d + 3 := fun d hd => hdir_tw_r d (hD_reach d (hC_sub hd)) hd
      have hdir_bdry : ∀ d ∈ B, dir d = (bdryFrame d).2 := by
        intro d hd
        obtain ⟨w, hv, he, hfr⟩ := hcollar d hd
        have h1 := dir_walkDart_eq hD_nf hdir_nf hdir_tw (dualWalkValid_mono hColS hCcolC hv)
        rw [he, hdir0] at h1
        rw [h1, walkDevFrame_dir_indep (0, 0) (bdryFrame d_bd).1 (bdryFrame d_bd).2 w, hfr]
      -- Step 2: build `pos` via `build_pos_of_primal_H1`:
      obtain ⟨pos, hpos0, hpos_nf_r, hpos_tw_r⟩ := build_pos_of_primal_H1 G.toPlaneTri DiskD DiskD C dir
        hD_nf Finset.Subset.rfl hD_nf hC_sub hC_tw hC_int hH1
        (fun α hα => by
          obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => hα d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
          exact ⟨c₀, fun d hd htw => hc₀ d (Finset.mem_filter.mpr ⟨hd, htw⟩)⟩)
        (fun d hd htw => hbdry_cyc d (Finset.mem_filter.mpr ⟨hd, htw⟩))
        (fun d hd htw hhead => hCcolC (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd, htw⟩, Or.inr hhead⟩))
        hdir_nf (fun d hd _ => hd) hdir_tw
        (by rw [Finset.sum_congr rfl fun d hd => by rw [hdir_bdry d hd]]; exact hbdry_vec0)
        hint_full
        (fun α _ hα_out => by
          have ⟨hAll, _⟩ := hslit_const α hα_out
          refine ⟨α X, fun v _ _ ⟨d, hdD, htwD, hhd, hdnotC⟩ => ?_⟩
          have hdCut : d ∈ Cut := by
            by_contra hnot; exact hdnotC (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hdD, htwD⟩, hnot⟩)
          rcases Finset.mem_union.mp hdCut with h1 | h2
          · rw [← hhd]; exact (hAll d (List.mem_toFinset.mp h1)).2
          · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
            have : T.head (T.twin e) = T.vert e := by unfold DartTri.head; rw [T.twin_invol]
            rw [← hhd, this]; exact (hAll e (List.mem_toFinset.mp he)).1)
        d_bd hd_bd_D (bdryFrame d_bd).1
      let frame : D → DevFrame := fun d => (pos d, dir d)
      have hfr_nf : ∀ d ∈ DiskD, frame (T.nextF d) = stepNextF (frame d) := fun d hd =>
        Prod.ext (hpos_nf_r d (hD_reach d hd) hd) (hdir_nf d hd)
      have hfr_tw : ∀ d ∈ C, frame (T.twin d) = stepTwin (frame d) := fun d hd =>
        Prod.ext (hpos_tw_r d (hD_reach d (hC_sub hd)) hd) (hdir_tw d hd)
      have hhd_T : T.vert (slit.head hne) = X := hhd
      have hlt_T : T.head (slit.getLast hne) = A := hlt
      set e_first := slit.head hne
      set e_last := slit.getLast hne
      set pX := (frame e_first).1
      set pA := (stepTwin (frame e_last)).1
      set gA := EisIso.rotAround pA (-Fin.ofNat 6 (G.deg A))
      -- Helper: `T.rotVInv` orbit properties around any vertex `v`:
      have hrotVInv_pow : ∀ d : D, T.rotVInv^[G.deg (T.vert d)] d = d := by
        intro d
        have h1 : T.rotV^[G.deg (T.vert d)] (T.rotVInv^[G.deg (T.vert d)] d) = d := by
          generalize G.deg (T.vert d) = n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.rotV_rotVInv, ih]
        have h2 : T.rotV^[G.deg (T.vert d)] (T.rotVInv^[G.deg (T.vert d)] d) = T.rotVInv^[G.deg (T.vert d)] d := by
          have hv : T.vert (T.rotVInv^[G.deg (T.vert d)] d) = T.vert d := by
            generalize G.deg (T.vert d) = n
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [Function.iterate_succ_apply']
              have : T.vert (T.rotVInv (T.rotVInv^[n] d)) = T.vert (T.rotVInv^[n] d) := by
                have := T.vert_rotV (T.rotVInv (T.rotVInv^[n] d))
                rw [T.rotV_rotVInv] at this; exact this.symm
              rw [this, ih]
          have hpow := G.rotV_pow_deg (T.rotVInv^[G.deg (T.vert d)] d)
          rwa [hv] at hpow
        exact h2.symm.trans h1
      have hrotVInv_trans : ∀ d₁ d₂ : D, T.vert d₁ = T.vert d₂ →
          ∃ r < G.deg (T.vert d₁), T.rotVInv^[r] d₁ = d₂ := by
        intro d₁ d₂ hv
        obtain ⟨k, hkl, hk⟩ := G.rotV_trans d₂ d₁ hv.symm
        rw [← hv] at hkl
        refine ⟨k, hkl, ?_⟩
        have hinv : ∀ n x, T.rotVInv^[n] (T.rotV^[n] x) = x := by
          intro n; induction n with
          | zero => intro x; rfl
          | succ n ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, T.rotVInv_rotV]
        rw [← hk, hinv]
      have hrotVInv_inj : ∀ d k, 0 < k → k < G.deg (T.vert d) → T.rotVInv^[k] d ≠ d := by
        intro d k hk0 hkl heq
        have hinv : ∀ n x, T.rotV^[n] (T.rotVInv^[n] x) = x := by
          intro n; induction n with
          | zero => intro x; rfl
          | succ n ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, T.rotV_rotVInv]
        have := congrArg (T.rotV^[k]) heq
        rw [hinv] at this
        exact G.rotV_inj_lt d k hk0 hkl this.symm
      -- Helper: for any `e ∈ slit`, `T.vert e` and `T.head e` only have known darts in `Cut`!
      have hvert_slit_inj : ∀ i j : Fin slit.length, T.vert slit[i] = T.vert slit[j] → i = j := by
        intro i j heq
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have h2 : (⟨i.val, by simp⟩ : Fin (slit.map T.vert).length) =
                  ⟨j.val, by simp⟩ := hinj (by simpa using heq)
        have h2v := congrArg Fin.val h2
        exact Fin.ext h2v
      have hCut_at_A : ∀ d, T.vert d = A → d ∈ Cut → d = T.twin e_last := by
        intro d hdA hdCut
        rcases Finset.mem_union.mp hdCut with h1 | h2
        · exact absurd hdA (hnoA d (List.mem_toFinset.mp h1))
        · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
          by_cases hkl : k = slit.length - 1
          · congr 1; dsimp only [e_last]; rw [List.getLast_eq_getElem]; exact dart_get_eq hkl
          · exfalso
            have h1 : T.head (slit[k]'hk) = T.vert (slit[k + 1]'(by omega)) := hchain ⟨k, by omega⟩
            exact hnoA _ (List.getElem_mem _) (h1.symm.trans hdA)
      have hCut_at_X : ∀ d, T.vert d = X → d ∈ Cut → d = e_first := by
        intro d hdX hdCut
        rcases Finset.mem_union.mp hdCut with h1 | h2
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
          have hk0 : k = 0 := congrArg Fin.val (hvert_slit_inj ⟨k, hk⟩ ⟨0, List.length_pos_of_ne_nil hne⟩ (by
            simp only [Fin.getElem_fin]; rw [hdX, ← hhd_T]; dsimp only [e_first]; rw [List.head_eq_getElem_zero]))
          dsimp only [e_first]; rw [List.head_eq_getElem_zero]; exact dart_get_eq hk0
        · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
          by_cases hkl : k = slit.length - 1
          · exfalso
            have h1 : T.head (slit[k]'hk) = A := by
              rw [← hlt_T]; dsimp only [e_last]; rw [List.getLast_eq_getElem]; congr 1; exact dart_get_eq hkl
            exact hXA (hdX.symm.trans h1)
          · exfalso
            have h1 : T.head (slit[k]'hk) = T.vert (slit[k + 1]'(by omega)) := hchain ⟨k, by omega⟩
            have hk1 : k + 1 = 0 := congrArg Fin.val (hvert_slit_inj ⟨k + 1, by omega⟩ ⟨0, List.length_pos_of_ne_nil hne⟩ (by
              simp only [Fin.getElem_fin]; unfold DartTri.head at h1; rw [← h1, hdX, ← hhd_T]; dsimp only [e_first]; rw [List.head_eq_getElem_zero]))
            omega
      have hCut_at_mid : ∀ i : Fin (slit.length - 1), ∀ d, T.vert d = T.head (slit[i.val]'(by omega)) →
          d ∈ Cut → d = T.twin (slit[i.val]'(by omega)) ∨ d = slit[i.val + 1]'(by omega) := by
        intro i d hdv hdCut
        rcases Finset.mem_union.mp hdCut with h1 | h2
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
          have hkeq : k = i.val + 1 := congrArg Fin.val (hvert_slit_inj ⟨k, hk⟩ ⟨i.val + 1, by omega⟩ (hdv.trans (hchain i)))
          exact Or.inr (dart_get_eq hkeq)
        · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
          by_cases hkl : k = slit.length - 1
          · exfalso
            have h1 : T.head (slit[k]'hk) = A := by
              rw [← hlt_T]; dsimp only [e_last]; rw [List.getLast_eq_getElem]; congr 1; exact dart_get_eq hkl
            exact hnoA _ (List.getElem_mem _) ((hchain i).symm.trans (hdv.symm.trans h1))
          · have hkeq : k + 1 = i.val + 1 := congrArg Fin.val (hvert_slit_inj ⟨k + 1, by omega⟩ ⟨i.val + 1, by omega⟩
              ((hchain ⟨k, by omega⟩).symm.trans (hdv.trans (hchain i))))
            exact Or.inl (congrArg T.twin (dart_get_eq (by omega)))
      -- Step 3: Check bank transition at `e_last` (around `A`)!
      have hbank_last : frame (T.twin e_last) = gA.applyFrame (stepTwin (frame e_last)) := by
        set d₀A := T.nextF e_last
        have hv_d0A : T.vert d₀A = A := (T.vert_nextF e_last).trans hlt
        have hrot_tw : T.rotVInv (T.twin e_last) = d₀A := by
          unfold DartTri.rotVInv; rw [T.twin_invol]
        have hstep_A : T.rotVInv^[G.deg A - 1] d₀A = T.twin e_last := by
          have h1 := hrotVInv_pow (T.twin e_last)
          have hv_tw : T.vert (T.twin e_last) = A := hlt
          rw [hv_tw] at h1
          have hdegA1 : 1 ≤ G.deg A := G.deg_pos A
          have h2 : T.rotVInv^[G.deg A] (T.twin e_last) = T.rotVInv^[G.deg A - 1] (T.rotVInv (T.twin e_last)) := by
            conv_lhs => rw [show G.deg A = (G.deg A - 1) + 1 by omega]
            exact Function.iterate_succ_apply T.rotVInv (G.deg A - 1) (T.twin e_last)
          rw [h2, hrot_tw] at h1; exact h1
        have huncut_A : ∀ m < G.deg A - 1, T.rotVInv^[m] d₀A ∈ C := by
          intro m hm
          have hv_m : T.vert (T.rotVInv^[m] d₀A) = A := by
            induction m with
            | zero => exact hv_d0A
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              have := T.vert_rotV (T.rotVInv (T.rotVInv^[k] d₀A))
              rw [T.rotV_rotVInv] at this; exact this.symm.trans (ihk (by omega))
          have ⟨h1, h2⟩ := (hslit_int e_last (List.getLast_mem hne)).2.2.2 _ (hv_m.trans hlt.symm)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, fun hCut => ?_⟩
          have heq := hCut_at_A _ hv_m hCut
          have h1' : T.rotVInv^[m + 1] (T.twin e_last) = T.twin e_last := by
            rw [Function.iterate_succ_apply, hrot_tw]; exact heq
          exact hrotVInv_inj (T.twin e_last) (m + 1) (by omega) (by change m + 1 < G.deg (T.head e_last); rw [hlt_T]; omega) h1'
        have ⟨hpA_eq, hdA_eq⟩ := frame_rotVInv_iter hfr_nf hfr_tw hC_sub hC_tw d₀A (G.deg A - 1) huncut_A
        rw [hstep_A] at hpA_eq hdA_eq
        have hd0A_fr : frame d₀A = stepNextF (frame e_last) := hfr_nf e_last (hslit_int e_last (List.getLast_mem hne)).1
        have hp_d0A : (frame d₀A).1 = pA := by
          rw [hd0A_fr]; dsimp only [pA, stepNextF, stepTwin]
        have hk_d0A : (frame d₀A).2 = (frame e_last).2 + 2 := by
          rw [hd0A_fr]; rfl
        refine Prod.ext ?_ ?_
        · rw [hpA_eq, hp_d0A]; dsimp only [gA, EisIso.applyFrame]
          exact (EisIso.rotAround_apply_self pA _).symm
        · rw [hdA_eq, hk_d0A]; dsimp only [gA, EisIso.applyFrame, EisIso.rotAround, stepTwin]
          have hdegA1 : 1 ≤ G.deg A := G.deg_pos A
          have hmod : (2 : Fin 6) - Fin.ofNat 6 (G.deg A - 1) = -Fin.ofNat 6 (G.deg A) + 3 := by
            have hstep : Fin.ofNat 6 (G.deg A) = Fin.ofNat 6 (G.deg A - 1) + 1 := by
              ext; simp only [Fin.val_add, Fin.val_one, Fin.val_ofNat]; omega
            rw [hstep]; generalize Fin.ofNat 6 (G.deg A - 1) = x; fin_cases x <;> decide
          calc (frame e_last).2 + 2 - Fin.ofNat 6 (G.deg A - 1)
              = (frame e_last).2 + (2 - Fin.ofNat 6 (G.deg A - 1)) := by abel
            _ = (frame e_last).2 + (-Fin.ofNat 6 (G.deg A) + 3) := by rw [hmod]
            _ = -Fin.ofNat 6 (G.deg A) + ((frame e_last).2 + 3) := by abel
      -- Step 4: Walk backwards along `slit` (index `k` from `slit.length - 1` down to `0`)!
      have hmid_step : ∀ i : Fin (slit.length - 1),
          (stepTwin (frame (slit[i.val]'(by omega)))).1 = (frame (slit[i.val + 1]'(by omega))).1 ∧
          (frame (T.twin (slit[i.val + 1]'(by omega))) = gA.applyFrame (stepTwin (frame (slit[i.val + 1]'(by omega)))) →
            frame (T.twin (slit[i.val]'(by omega))) = gA.applyFrame (stepTwin (frame (slit[i.val]'(by omega))))) := by
        intro i
        set e_i := slit[i.val]'(by omega)
        set e_j := slit[i.val + 1]'(by omega)
        set v := T.head e_i
        have hv_ej : T.vert e_j = v := (hchain i).symm
        have hv_neX : v ≠ X := by
          intro h
          have hk0 : i.val + 1 = 0 := congrArg Fin.val (hvert_slit_inj ⟨i.val + 1, by omega⟩ ⟨0, List.length_pos_of_ne_nil hne⟩ (by
            simp only [Fin.getElem_fin]; rw [hv_ej, h, ← hhd_T]; dsimp only [e_first]; rw [List.head_eq_getElem_zero]))
          omega
        have hv_neA : v ≠ A := fun h => hnoA e_j (List.getElem_mem _) (hv_ej.trans h)
        have hdeg6 : G.deg v = 6 := honly v hv_neX hv_neA
        have he_i_in : e_i ∈ slit := List.getElem_mem _
        have he_j_in : e_j ∈ slit := List.getElem_mem _
        have htw_ne_ej : T.twin e_i ≠ e_j := by
          intro heq
          have hhd_eq : T.head e_j = T.vert e_i := by
            rw [← heq]; unfold DartTri.head; rw [T.twin_invol]
          by_cases hjl : i.val + 1 = slit.length - 1
          · have hA : T.head e_j = A := by
              rw [← hlt_T]; dsimp only [e_last]; rw [List.getLast_eq_getElem]; congr 1; exact dart_get_eq hjl
            exact hnoA e_i he_i_in (hhd_eq.symm.trans hA)
          · have h2 : T.head e_j = T.vert (slit[i.val + 2]'(by omega)) := hchain ⟨i.val + 1, by omega⟩
            have hidx_eq : i.val + 2 = i.val := congrArg Fin.val (hvert_slit_inj ⟨i.val + 2, by omega⟩ ⟨i.val, by omega⟩ (h2.symm.trans hhd_eq))
            omega
        obtain ⟨r, hr_lt, hr_eq⟩ := hrotVInv_trans (T.twin e_i) e_j hv_ej.symm
        have hv_tw : T.vert (T.twin e_i) = v := rfl
        rw [hv_tw, hdeg6] at hr_lt
        have hr_pos : 1 ≤ r := by
          by_contra h0; have hr0 : r = 0 := by omega
          rw [hr0] at hr_eq; exact htw_ne_ej hr_eq
        -- Right arc: `r - 1` uncut steps from `d_1 = T.nextF e_i` to `e_j`!
        set d_1 := T.nextF e_i
        have hrot_tw_i : T.rotVInv (T.twin e_i) = d_1 := by unfold DartTri.rotVInv; rw [T.twin_invol]
        have hright_end : T.rotVInv^[r - 1] d_1 = e_j := by
          rw [← hrot_tw_i, ← Function.iterate_succ_apply, show (r - 1).succ = r by omega]; exact hr_eq
        have hright_uncut : ∀ m < r - 1, T.rotVInv^[m] d_1 ∈ C := by
          intro m hm
          have hv_m : T.vert (T.rotVInv^[m] d_1) = v := by
            induction m with
            | zero => exact T.vert_nextF e_i
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              have := T.vert_rotV (T.rotVInv (T.rotVInv^[k] d_1))
              rw [T.rotV_rotVInv] at this; exact this.symm.trans (ihk (by omega))
          have ⟨h1, h2⟩ := (hslit_int e_i he_i_in).2.2.2 _ hv_m
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, fun hCut => ?_⟩
          rcases hCut_at_mid i _ hv_m hCut with h | h
          · have h1' : T.rotVInv^[m + 1] (T.twin e_i) = T.twin e_i := by
              rw [Function.iterate_succ_apply, hrot_tw_i]; exact h
            exact hrotVInv_inj (T.twin e_i) (m + 1) (by omega) (by rw [hv_tw, hdeg6]; omega) h1'
          · have h1' : T.rotVInv^[m + 1] (T.twin e_i) = T.rotVInv^[r] (T.twin e_i) := by
              rw [Function.iterate_succ_apply, hrot_tw_i, h, hr_eq]
            have h2' := cycle_orbit_inj T.rotVInv (T.twin e_i) 6 (by rw [← hdeg6, ← hv_tw]; exact hrotVInv_pow _)
              (fun k hk0 hkl => hrotVInv_inj (T.twin e_i) k hk0 (by rw [hv_tw, hdeg6]; exact hkl))
              (by omega) hr_lt h1'
            omega
        have ⟨hp_r, hd_r⟩ := frame_rotVInv_iter hfr_nf hfr_tw hC_sub hC_tw d_1 (r - 1) hright_uncut
        rw [hright_end] at hp_r hd_r
        have hd1_fr : frame d_1 = stepNextF (frame e_i) := hfr_nf e_i (hslit_int e_i he_i_in).1
        have hp_mid : (stepTwin (frame e_i)).1 = (frame e_j).1 := by
          rw [hp_r, hd1_fr]; rcases frame e_i with ⟨p, k⟩; rfl
        refine ⟨hp_mid, fun hbank_j => ?_⟩
        -- Left arc: `5 - r` uncut steps from `d_2 = T.nextF (T.twin e_j)` to `T.twin e_i`!
        set d_2 := T.nextF (T.twin e_j)
        have hrot_ej : T.rotVInv e_j = d_2 := rfl
        have hleft_end : T.rotVInv^[5 - r] d_2 = T.twin e_i := by
          rw [← hrot_ej, ← Function.iterate_succ_apply, ← hr_eq, ← Function.iterate_add_apply,
              show 5 - r + 1 + r = 6 by omega]
          have := hrotVInv_pow (T.twin e_i); rwa [hv_tw, hdeg6] at this
        have hleft_uncut : ∀ m < 5 - r, T.rotVInv^[m] d_2 ∈ C := by
          intro m hm
          have hv_m : T.vert (T.rotVInv^[m] d_2) = v := by
            induction m with
            | zero => have := T.vert_nextF (T.twin e_j); rw [T.twin_invol] at this; exact this.trans hv_ej
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              have := T.vert_rotV (T.rotVInv (T.rotVInv^[k] d_2))
              rw [T.rotV_rotVInv] at this; exact this.symm.trans (ihk (by omega))
          have ⟨h1, h2⟩ := (hslit_int e_i he_i_in).2.2.2 _ hv_m
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, fun hCut => ?_⟩
          rcases hCut_at_mid i _ hv_m hCut with h | h
          · have h1' : T.rotVInv^[r + m + 1] (T.twin e_i) = T.twin e_i := by
              rw [show r + m + 1 = (m + 1) + r by omega, Function.iterate_add_apply, hr_eq,
                  Function.iterate_succ_apply, hrot_ej]; exact h
            exact hrotVInv_inj (T.twin e_i) (r + m + 1) (by omega) (by rw [hv_tw, hdeg6]; omega) h1'
          · have h1' : T.rotVInv^[m + 1] e_j = e_j := by
              rw [Function.iterate_succ_apply, hrot_ej]; exact h
            exact hrotVInv_inj e_j (m + 1) (by omega) (by rw [hv_ej, hdeg6]; omega) h1'
        have ⟨hp_l, hd_l⟩ := frame_rotVInv_iter hfr_nf hfr_tw hC_sub hC_tw d_2 (5 - r) hleft_uncut
        rw [hleft_end] at hp_l hd_l
        have hd2_fr : frame d_2 = stepNextF (frame (T.twin e_j)) := hfr_nf (T.twin e_j) (hslit_int e_j he_j_in).2.1
        refine Prod.ext ?_ ?_
        · have h1 : (frame d_2).1 = (stepTwin (frame (T.twin e_j))).1 := by
            rw [hd2_fr]; rcases frame (T.twin e_j) with ⟨p, k⟩; rfl
          have h2 : stepTwin (frame (T.twin e_j)) = gA.applyFrame (frame e_j) := by
            rw [hbank_j, ← EisIso.applyFrame_stepTwin, stepTwin_invol]
          rw [hp_l, h1, h2]; dsimp only [EisIso.applyFrame]; rw [← hp_mid]
        · rw [hd_l, hd2_fr, hbank_j]
          dsimp only [stepNextF, EisIso.applyFrame, stepTwin]
          rw [hd_r, hd1_fr]; dsimp only [stepNextF]
          have hmod_r : (2 : Fin 6) - Fin.ofNat 6 (r - 1) + 3 + 2 - Fin.ofNat 6 (5 - r) = 3 := by
            have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
          calc gA.rot + ((frame e_i).2 + 2 - Fin.ofNat 6 (r - 1) + 3) + 2 - Fin.ofNat 6 (5 - r)
              = gA.rot + (frame e_i).2 + (2 - Fin.ofNat 6 (r - 1) + 3 + 2 - Fin.ofNat 6 (5 - r)) := by abel
            _ = gA.rot + (frame e_i).2 + 3 := by rw [hmod_r]
            _ = gA.rot + ((frame e_i).2 + 3) := by abel
      -- Propagate `hbank` from `slit.length - 1` down to every `k < slit.length`!
      have hbank_idx : ∀ d : ℕ, ∀ k : ℕ, (hk : k < slit.length) → slit.length - 1 - k = d →
          frame (T.twin (slit[k]'hk)) = gA.applyFrame (stepTwin (frame (slit[k]'hk))) := by
        intro d
        induction d with
        | zero =>
          intro k hk h0
          have hkl : k = slit.length - 1 := by omega
          have heq : slit[k]'hk = e_last := by dsimp only [e_last]; rw [List.getLast_eq_getElem]; exact dart_get_eq hkl
          rw [heq]; exact hbank_last
        | succ d ih =>
          intro k hk hd
          have hih := ih (k + 1) (by omega) (by omega)
          exact (hmid_step ⟨k, by omega⟩).2 hih
      have hbank_all : ∀ e ∈ slit, frame (T.twin e) = gA.applyFrame (stepTwin (frame e)) := by
        intro e he; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        exact hbank_idx (slit.length - 1 - k) k hk rfl
      -- Step 5: Check closure around `X` (`(rotAround pX (-deg X)) ∘ gA = id`)!
      have hhol_id : (EisIso.rotAround pX (-Fin.ofNat 6 (G.deg X))).comp gA = EisIso.id := by
        set d₀X := T.nextF (T.twin e_first)
        have hrot_e0 : T.rotVInv e_first = d₀X := rfl
        have hv_e0 : T.vert e_first = X := hhd
        have hstep_X : T.rotVInv^[G.deg X - 1] d₀X = e_first := by
          have h1 := hrotVInv_pow e_first
          rw [hv_e0] at h1
          have hdegX1 : 1 ≤ G.deg X := G.deg_pos X
          have h2 : T.rotVInv^[G.deg X] e_first = T.rotVInv^[G.deg X - 1] (T.rotVInv e_first) := by
            conv_lhs => rw [show G.deg X = (G.deg X - 1) + 1 by omega]
            exact Function.iterate_succ_apply T.rotVInv (G.deg X - 1) e_first
          rw [h2, hrot_e0] at h1; exact h1
        have huncut_X : ∀ m < G.deg X - 1, T.rotVInv^[m] d₀X ∈ C := by
          intro m hm
          have hv_m : T.vert (T.rotVInv^[m] d₀X) = X := by
            induction m with
            | zero =>
              have := T.vert_nextF (T.twin e_first); rw [T.twin_invol] at this; exact this.trans hv_e0
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              have := T.vert_rotV (T.rotVInv (T.rotVInv^[k] d₀X))
              rw [T.rotV_rotVInv] at this; exact this.symm.trans (ihk (by omega))
          have ⟨h1, h2⟩ := (hslit_int e_first (List.head_mem hne)).2.2.1 _ (hv_m.trans hv_e0.symm)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, fun hCut => ?_⟩
          have heq := hCut_at_X _ hv_m hCut
          have h1' : T.rotVInv^[m + 1] e_first = e_first := by
            rw [Function.iterate_succ_apply, hrot_e0]; exact heq
          exact hrotVInv_inj e_first (m + 1) (by omega) (by rw [hv_e0]; omega) h1'
        have ⟨hpX_eq, hdX_eq⟩ := frame_rotVInv_iter hfr_nf hfr_tw hC_sub hC_tw d₀X (G.deg X - 1) huncut_X
        rw [hstep_X] at hpX_eq hdX_eq
        have hd0X_fr : frame d₀X = stepNextF (frame (T.twin e_first)) :=
          hfr_nf (T.twin e_first) (hslit_int e_first (List.head_mem hne)).2.1
        have hbank0 := hbank_all e_first (List.head_mem hne)
        have hfix : gA.apply pX = pX := by
          have h1 : (frame d₀X).1 = (stepTwin (frame (T.twin e_first))).1 := by
            rw [hd0X_fr]; rcases frame (T.twin e_first) with ⟨p, k⟩; rfl
          have h2 : stepTwin (frame (T.twin e_first)) = gA.applyFrame (frame e_first) := by
            rw [hbank0, ← EisIso.applyFrame_stepTwin, stepTwin_invol]
          have h3 : (frame e_first).1 = gA.apply (frame e_first).1 := by
            conv_lhs => rw [hpX_eq, h1, h2]
            rfl
          exact h3.symm
        have hrot_sum : -Fin.ofNat 6 (G.deg X) + gA.rot = 0 := by
          rw [hd0X_fr, hbank0] at hdX_eq
          dsimp only [stepNextF, EisIso.applyFrame, stepTwin] at hdX_eq
          have hdegX1 : 1 ≤ G.deg X := G.deg_pos X
          have hstep : Fin.ofNat 6 (G.deg X) = Fin.ofNat 6 (G.deg X - 1) + 1 := by
            ext; simp only [Fin.val_add, Fin.val_one, Fin.val_ofNat]; omega
          have hmod : (3 : Fin 6) + 2 - Fin.ofNat 6 (G.deg X - 1) = -Fin.ofNat 6 (G.deg X) := by
            rw [hstep]; generalize Fin.ofNat 6 (G.deg X - 1) = x; fin_cases x <;> decide
          have heq0 : (frame e_first).2 = (frame e_first).2 + (gA.rot + -Fin.ofNat 6 (G.deg X)) := by
            calc (frame e_first).2
                = gA.rot + ((frame e_first).2 + 3) + 2 - Fin.ofNat 6 (G.deg X - 1) := hdX_eq
              _ = (frame e_first).2 + (gA.rot + (3 + 2 - Fin.ofNat 6 (G.deg X - 1))) := by abel
              _ = (frame e_first).2 + (gA.rot + -Fin.ofNat 6 (G.deg X)) := by rw [hmod]
          have h0 : gA.rot + -Fin.ofNat 6 (G.deg X) = 0 := by
            have := congrArg (fun x => x - (frame e_first).2) heq0
            simpa using this.symm
          rwa [add_comm] at h0
        -- An isometry `h` with `h.rot = 0` and `h.apply pX = pX` is `EisIso.id`!
        set H := (EisIso.rotAround pX (-Fin.ofNat 6 (G.deg X))).comp gA
        have hHrot : H.rot = 0 := hrot_sum
        have hHfix : H.apply pX = pX := by
          rw [EisIso.apply_comp, hfix, EisIso.rotAround_apply_self]
        have hHtrans : H.trans = (0, 0) := by
          unfold EisIso.apply at hHfix
          rw [hHrot, rotEis_zero] at hHfix
          have h1 := congrArg Prod.fst hHfix; have h2 := congrArg Prod.snd hHfix
          simp only [eAdd] at h1 h2
          exact Prod.ext (by omega) (by omega)
        rcases hH_eq : H with ⟨r, t⟩
        rw [hH_eq] at hHrot hHtrans
        change r = 0 at hHrot; change t = (0, 0) at hHtrans
        subst hHrot; subst hHtrans; rfl
      refine ⟨frame, pX, pA, hfr_nf, ?_, ?_, hbank_all, fun i => (hmid_step i).1, rfl, rfl, hhol_id⟩
      · intro d hd htw hns1 hns2
        refine hfr_tw d (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hd, htw⟩, fun hCut => ?_⟩)
        rcases Finset.mem_union.mp hCut with h1 | h2
        · exact hns1 (List.mem_toFinset.mp h1)
        · rcases Finset.mem_image.mp h2 with ⟨e, he, heq⟩
          exact hns2 (by rw [← heq, T.twin_invol]; exact List.mem_toFinset.mp he)
      · intro d hd htw
        exact hmatch_bdry DiskD C frame hColS hCcolC hD_nf hfr_nf hfr_tw
          (Prod.ext hpos0 hdir0) d (Finset.mem_filter.mpr ⟨hd, htw⟩)

/-! ### Universal cluster holonomy formula and two-cluster height/holonomy theorem -/

/-- **Universal Cluster Holonomy Identity**: For ANY `twin`-closed cut `Cut ⊆ C_all` and any
strictly-interior cluster `(V_i, Cut_i)` (`Cut_i` is `twin`-closed and consists of all `Cut`-darts
with tail in `V_i`), the translational holonomy `b_i = ∑_{d ∈ C_all, head d ∈ V_i} τ(d)` equals
`-∑_{y ∈ Cut_i} unitVec (dir y)`! -/
theorem cluster_holonomy_eq_neg_sum_unitVec (G : PlaneTri D V) (DiskD Cut Cut_i : Finset D)
    (V_i : Finset V) (dir : D → Fin 6)
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hCut_tw : ∀ d ∈ Cut, G.T.twin d ∈ Cut)
    (hCuti_sub : Cut_i ⊆ Cut)
    (hCuti_tw : ∀ d ∈ Cut_i, G.T.twin d ∈ Cut_i)
    (hVi_int : ∀ v ∈ V_i, ∀ d : D, G.T.vert d = v → d ∈ DiskD ∧ G.T.twin d ∈ DiskD)
    (hCuti_iff : ∀ d ∈ Cut, G.T.vert d ∈ V_i ↔ d ∈ Cut_i)
    (hdir_nf : ∀ d ∈ DiskD, dir (G.T.nextF d) = dir d + 2) :
    let T := G.T
    let C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
    let C := C_all \ Cut
    let τ : D → Eis := fun d =>
      if d ∈ C then trialPos T dir d + unitVec (dir d) - trialPos T dir (T.twin d) else (0, 0)
    ∑ d ∈ C_all.filter (fun d => T.head d ∈ V_i), τ d =
      -(∑ y ∈ Cut_i, unitVec (dir y)) := by
  dsimp only
  set T := G.T
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set C := C_all \ Cut
  set τ : D → Eis := fun d =>
    if d ∈ C then trialPos T dir d + unitVec (dir d) - trialPos T dir (T.twin d) else (0, 0)
  have hdir_rep : ∀ d ∈ DiskD,
      dir (T.nextF (faceRep T d)) = dir (faceRep T d) + 2 ∧
      dir (T.prevF (faceRep T d)) = dir (faceRep T d) + 4 := by
    intro d hd
    have hmem := faceRep_mem T d
    have hrepD : faceRep T d ∈ DiskD := by
      simp only [faceSet, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · rw [h]; exact hd
      · rw [h]; exact hD_nf d hd
      · rw [h]; exact hD_nf _ (hD_nf d hd)
    refine ⟨hdir_nf _ hrepD, ?_⟩
    unfold DartTri.prevF; rw [hdir_nf _ (hD_nf _ hrepD), hdir_nf _ hrepD]
    generalize dir (faceRep T d) = k; fin_cases k <;> rfl
  set Out := C_all.filter (fun y => T.vert y ∈ V_i)
  -- Reindex `d ↦ y = T.twin d` from `head d ∈ V_i` to `Out` (`vert y ∈ V_i`)!
  have hreindex : ∑ d ∈ C_all.filter (fun d => T.head d ∈ V_i), τ d =
      ∑ y ∈ Out, if y ∈ C then trialPos T dir (T.rotVInv y) - trialPos T dir y else (0, 0) := by
    refine Finset.sum_bij (fun d _ => T.twin d) ?_ ?_ ?_ ?_
    · intro d hd
      have ⟨hdC, hdV⟩ := Finset.mem_filter.mp hd
      have ⟨hdD, htwD⟩ := Finset.mem_filter.mp hdC
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htwD, by rw [T.twin_invol]; exact hdD⟩, hdV⟩
    · intro d₁ _ d₂ _ h; have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this
    · intro y hy
      have ⟨hyC, hyV⟩ := Finset.mem_filter.mp hy
      have ⟨hyD, htwD⟩ := Finset.mem_filter.mp hyC
      refine ⟨T.twin y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htwD, by rw [T.twin_invol]; exact hyD⟩, ?_⟩, T.twin_invol y⟩
      unfold DartTri.head; rw [T.twin_invol]; exact hyV
    · intro d hd
      have ⟨hdC, _⟩ := Finset.mem_filter.mp hd
      have ⟨hdD, _⟩ := Finset.mem_filter.mp hdC
      have hC_iff : d ∈ C ↔ T.twin d ∈ C := by
        simp only [C, Finset.mem_sdiff]
        have ⟨_, htwD⟩ := Finset.mem_filter.mp hdC
        have h1 : T.twin d ∈ C_all := Finset.mem_filter.mpr ⟨htwD, by rw [T.twin_invol]; exact hdD⟩
        exact ⟨fun ⟨_, hnot⟩ => ⟨h1, fun h => hnot (by have := hCut_tw _ h; rwa [T.twin_invol] at this)⟩,
               fun ⟨_, hnot⟩ => ⟨hdC, fun h => hnot (hCut_tw d h)⟩⟩
      dsimp only [τ]
      by_cases hmem : d ∈ C
      · simp only [hmem, hC_iff.mp hmem, ↓reduceIte]
        have hrot : T.rotVInv (T.twin d) = T.nextF d := by unfold DartTri.rotVInv; rw [T.twin_invol]
        rw [hrot, trialPos_nextF T dir d (hdir_rep d hdD)]
        rfl
      · simp only [hmem, mt hC_iff.mpr hmem, ↓reduceIte]
  -- `T.rotVInv` is a bijection on `Out`, so `∑_{y ∈ Out} (trialPos (rotVInv y) - trialPos y) = 0`!
  have hrot_sum : ∑ y ∈ Out, (trialPos T dir (T.rotVInv y) - trialPos T dir y) = (0, 0) := by
    rw [Finset.sum_sub_distrib]
    have hbij : ∑ y ∈ Out, trialPos T dir (T.rotVInv y) = ∑ y ∈ Out, trialPos T dir y := by
      refine Finset.sum_bij (fun y _ => T.rotVInv y) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y hy
        have ⟨_, hyV⟩ := Finset.mem_filter.mp hy
        have hvy : T.vert (T.rotVInv y) = T.vert y := by
          have := T.vert_rotV (T.rotVInv y); rw [T.rotV_rotVInv] at this; exact this.symm
        have ⟨h1, h2⟩ := hVi_int (T.vert y) hyV (T.rotVInv y) hvy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, hvy.symm ▸ hyV⟩
      · intro y₁ _ y₂ _ h; have := congrArg T.rotV h; rwa [T.rotV_rotVInv, T.rotV_rotVInv] at this
      · intro y hy
        have ⟨_, hyV⟩ := Finset.mem_filter.mp hy
        have hvy : T.vert (T.rotV y) = T.vert y := T.vert_rotV y
        have ⟨h1, h2⟩ := hVi_int (T.vert y) hyV (T.rotV y) hvy
        exact ⟨T.rotV y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, hvy.symm ▸ hyV⟩, T.rotVInv_rotV y⟩
    rw [hbij, sub_self]; rfl
  -- Split `Out` into `Out ∩ C` and `Out \ C = Cut_i`!
  have hOut_notC : Out.filter (fun y => y ∉ C) = Cut_i := by
    ext y; simp only [Out, C, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hyC, hyV⟩, hnot⟩
      have hyCut : y ∈ Cut := by by_contra h; exact hnot ⟨hyC, h⟩
      exact (hCuti_iff y hyCut).mp hyV
    · intro hyi
      have hyCut := hCuti_sub hyi
      have hyV := (hCuti_iff y hyCut).mpr hyi
      have ⟨h1, h2⟩ := hVi_int (T.vert y) hyV y rfl
      exact ⟨⟨Finset.mem_filter.mpr ⟨h1, h2⟩, hyV⟩, fun h => h.2 hyCut⟩
  have hsplit : ∑ y ∈ Out, (if y ∈ C then trialPos T dir (T.rotVInv y) - trialPos T dir y else (0, 0)) +
      ∑ y ∈ Cut_i, (trialPos T dir (T.rotVInv y) - trialPos T dir y) = (0, 0) := by
    have h1 : ∑ y ∈ Out, (if y ∈ C then trialPos T dir (T.rotVInv y) - trialPos T dir y else (0, 0)) =
        ∑ y ∈ Out.filter (fun y => y ∈ C), (trialPos T dir (T.rotVInv y) - trialPos T dir y) := by
      rw [← Finset.sum_filter_add_sum_filter_not Out (fun y => y ∈ C)]
      have h0 : ∑ y ∈ Out.filter (fun y => ¬ y ∈ C),
          (if y ∈ C then trialPos T dir (T.rotVInv y) - trialPos T dir y else (0, 0)) = 0 :=
        Finset.sum_eq_zero fun y hy => by simp only [Finset.mem_filter.mp hy |>.2, ↓reduceIte]; rfl
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun y hy => by simp only [Finset.mem_filter.mp hy |>.2, ↓reduceIte]
    rw [h1, ← hOut_notC, Finset.sum_filter_add_sum_filter_not, hrot_sum]
  -- Expand `trialPos (T.rotVInv y) = trialPos (T.twin y) + unitVec (dir (T.twin y))` on `Cut_i`!
  have hCuti_sum : ∑ y ∈ Cut_i, (trialPos T dir (T.rotVInv y) - trialPos T dir y) =
      ∑ y ∈ Cut_i, unitVec (dir y) := by
    have hterm : ∀ y ∈ Cut_i, trialPos T dir (T.rotVInv y) - trialPos T dir y =
        (trialPos T dir (T.twin y) - trialPos T dir y) + unitVec (dir (T.twin y)) := by
      intro y hy
      have hyV := (hCuti_iff y (hCuti_sub hy)).mpr hy
      have htwD : T.twin y ∈ DiskD := (hVi_int (T.vert y) hyV y rfl).2
      unfold DartTri.rotVInv
      rw [trialPos_nextF T dir (T.twin y) (hdir_rep (T.twin y) htwD)]
      rcases trialPos T dir (T.twin y) with ⟨a1, a2⟩; rcases trialPos T dir y with ⟨b1, b2⟩
      rcases unitVec (dir (T.twin y)) with ⟨u1, u2⟩
      ext <;> simp [eAdd] <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hdiff0 : ∑ y ∈ Cut_i, (trialPos T dir (T.twin y) - trialPos T dir y) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hbij : ∑ y ∈ Cut_i, trialPos T dir (T.twin y) = ∑ y ∈ Cut_i, trialPos T dir y :=
        Finset.sum_bij (fun y _ => T.twin y) (fun y hy => hCuti_tw y hy)
          (fun y₁ _ y₂ _ h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
          (fun y hy => ⟨T.twin y, hCuti_tw y hy, T.twin_invol y⟩) (fun _ _ => rfl)
      rw [hbij, sub_self]
    have hvec : ∑ y ∈ Cut_i, unitVec (dir (T.twin y)) = ∑ y ∈ Cut_i, unitVec (dir y) :=
      Finset.sum_bij (fun y _ => T.twin y) (fun y hy => hCuti_tw y hy)
        (fun y₁ _ y₂ _ h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
        (fun y hy => ⟨T.twin y, hCuti_tw y hy, T.twin_invol y⟩) (fun _ _ => rfl)
    rw [hdiff0, zero_add, hvec]
  rw [hreindex]
  rw [hCuti_sum] at hsplit
  exact eq_neg_of_add_eq_zero_left hsplit

set_option maxHeartbeats 800000 in
/-- **Two-Cluster Holonomy & Global Height Function Theorem** (for Proposition 6.4 `strip` and
Lemma 8.2): given ANY two vertex-disjoint, strictly-interior, vertex-connected, acyclic
`twin`-closed cuts `Cut₁, Cut₂` covering all exceptional vertices with zero total defect on each
cluster (`∑_{v ∈ V₁} defc v = 0`, `∑_{v ∈ V₂} defc v = 0`), there exist:
1. A flat direction field `dir : D → Fin 6` on `(DiskD, C_all \ (Cut₁ ∪ Cut₂))` agreeing with
   `bdryFrame` on `∂DiskD`;
2. Cluster holonomies `b₁ = -∑_{y ∈ Cut₁} unitVec (dir y)` and `b₂ = -∑_{y ∈ Cut₂} unitVec (dir y)`
   satisfying **`eAdd b₁ b₂ = (0, 0)`**;
3. A global integer height function `h : D → ℤ` advancing by `eCross b₁ (unitVec (dir d))`
   across every `nextF` and every uncut `twin`! -/
theorem two_forest_holonomy_and_height (G : HomotopyDiskPlane D V)
    (F₀ Cut₁ Cut₂ : Finset D) (V₁ V₂ : Finset V)
    (hV12_disj : Disjoint V₁ V₂)
    (hCut1_tw : ∀ d ∈ Cut₁, G.T.twin d ∈ Cut₁)
    (hCut2_tw : ∀ d ∈ Cut₂, G.T.twin d ∈ Cut₂)
    (hCut1_V : ∀ d ∈ Cut₁, G.T.vert d ∈ V₁)
    (hCut2_V : ∀ d ∈ Cut₂, G.T.vert d ∈ V₂)
    (hCut1_sub_F0 : Cut₁ ⊆ F₀) (hCut2_sub_F0 : Cut₂ ⊆ F₀)
    (hV1_conn : ∀ α : V → ℤ, (∀ d ∈ Cut₁, α (G.T.head d) = α (G.T.vert d)) → ∃ c₁ : ℤ, ∀ v ∈ V₁, α v = c₁)
    (hV2_conn : ∀ α : V → ℤ, (∀ d ∈ Cut₂, α (G.T.head d) = α (G.T.vert d)) → ∃ c₂ : ℤ, ∀ v ∈ V₂, α v = c₂)
    (hV1_bal : ∑ v ∈ V₁, G.defc v = 0)
    (hV2_bal : ∑ v ∈ V₂, G.defc v = 0)
    (hV_exc : ∀ v : V, G.deg v ≠ 6 → v ∈ V₁ ∨ v ∈ V₂)
    (hV1_ne : ∀ v ∈ V₁, ∃ d ∈ F₀, G.T.vert d = v)
    (hV2_ne : ∀ v ∈ V₂, ∃ d ∈ F₀, G.T.vert d = v)
    (hforest : IsForestDarts G.T (Cut₁ ∪ Cut₂)) :
    ∃ (R : ℕ) (DiskD : Finset D) (bdryFrame : D → DevFrame) (dir : D → Fin 6) (h : D → ℤ),
      2 ≤ R ∧ F₀ ⊆ DiskD ∧ (∀ d ∈ DiskD, G.T.nextF d ∈ DiskD) ∧
      DiskD.card = 3 * (R ^ 2 - 2) ∧
      (∀ d ∈ DiskD, dir (G.T.nextF d) = dir d + 2) ∧
      (∀ d ∈ DiskD, G.T.twin d ∈ DiskD → d ∉ Cut₁ → d ∉ Cut₂ → dir (G.T.twin d) = dir d + 3) ∧
      (∀ d ∈ DiskD, G.T.twin d ∉ DiskD → dir d = (bdryFrame d).2) ∧
      let b₁ : Eis := -(∑ y ∈ Cut₁, unitVec (dir y))
      let b₂ : Eis := -(∑ y ∈ Cut₂, unitVec (dir y))
      eAdd b₁ b₂ = (0, 0) ∧
      (∀ d ∈ DiskD, h (G.T.nextF d) = h d + eCross b₁ (unitVec (dir d))) ∧
      (∀ d ∈ DiskD, G.T.twin d ∈ DiskD → d ∉ Cut₁ → d ∉ Cut₂ →
        h (G.T.twin d) = h d + eCross b₁ (unitVec (dir d))) := by
  obtain ⟨R, DiskD, bdryFrame, d_bd, hR2, hF0sub, hD_nf, _, hF0int, hcard, hH1, hD_conn,
    _, hd_bd, hbdry_cyc, hbdry_conn, hbdry_deg6, hint_full, _, hbdry_vec0, hcollar⟩ :=
    G.large_disk_h1 F₀
  set T := G.T
  set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set V_bd := B.image T.vert
  set Collar := DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd)
  set C_col := C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)
  set Cut := Cut₁ ∪ Cut₂
  set C := C_all \ Cut
  have hCut_tw : ∀ d ∈ Cut, T.twin d ∈ Cut := fun d hd => by
    rcases Finset.mem_union.mp hd with h1 | h2
    · exact Finset.mem_union_left _ (hCut1_tw d h1)
    · exact Finset.mem_union_right _ (hCut2_tw d h2)
  have hC_sub : C ⊆ DiskD := fun d hd => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1
  have hC_tw : ∀ d ∈ C, T.twin d ∈ C := by
    intro d hd; have ⟨hdC, hdCut⟩ := Finset.mem_sdiff.mp hd
    have ⟨hdD, htwD⟩ := Finset.mem_filter.mp hdC
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨htwD, by rw [T.twin_invol]; exact hdD⟩,
      fun h => hdCut (by have := hCut_tw _ h; rwa [T.twin_invol] at this)⟩
  have hC_int : ∀ d ∈ C, T.twin d ∈ DiskD := fun d hd => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
  have hV1_int : ∀ v ∈ V₁, ∀ d : D, T.vert d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
    intro v hv d hd; obtain ⟨e, heF0, hev⟩ := hV1_ne v hv
    exact hF0int e heF0 d (Or.inl (hd.trans hev.symm))
  have hV2_int : ∀ v ∈ V₂, ∀ d : D, T.vert d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
    intro v hv d hd; obtain ⟨e, heF0, hev⟩ := hV2_ne v hv
    exact hF0int e heF0 d (Or.inl (hd.trans hev.symm))
  have hV1_disj_bd : Disjoint V₁ V_bd := Finset.disjoint_left.mpr fun v hv1 hvbd => by
    rcases Finset.mem_image.mp hvbd with ⟨x, hxB, rfl⟩
    exact (Finset.mem_filter.mp hxB).2 (hV1_int _ hv1 x rfl).2
  have hV2_disj_bd : Disjoint V₂ V_bd := Finset.disjoint_left.mpr fun v hv2 hvbd => by
    rcases Finset.mem_image.mp hvbd with ⟨x, hxB, rfl⟩
    exact (Finset.mem_filter.mp hxB).2 (hV2_int _ hv2 x rfl).2
  have hCcolC : C_col ⊆ C := by
    intro d hd
    have ⟨hdC, hdV⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_sdiff.mpr ⟨hdC, fun hdCut => ?_⟩
    rcases Finset.mem_union.mp hdCut with h1 | h2
    · rcases hdV with h | h
      · exact Finset.disjoint_left.mp hV1_disj_bd (hCut1_V d h1) h
      · exact Finset.disjoint_left.mp hV1_disj_bd (hCut1_V (T.twin d) (hCut1_tw d h1)) h
    · rcases hdV with h | h
      · exact Finset.disjoint_left.mp hV2_disj_bd (hCut2_V d h2) h
      · exact Finset.disjoint_left.mp hV2_disj_bd (hCut2_V (T.twin d) (hCut2_tw d h2)) h
  have hColS : Collar ⊆ DiskD := Finset.filter_subset _ _
  have hd_bd_D : d_bd ∈ DiskD := (Finset.mem_filter.mp hd_bd).1
  have hD_reach : ∀ d ∈ DiskD, DualReach T DiskD C d_bd d :=
    dual_connected_of_forest_cut G.toPlaneTri DiskD Cut hD_nf hCut_tw hD_conn hforest d_bd hd_bd_D
      (fun d hd htw => by
        obtain ⟨w, hv, he, _⟩ := hcollar d (Finset.mem_filter.mpr ⟨hd, htw⟩)
        exact ⟨w, dualWalkValid_mono hColS hCcolC hv, he⟩)
  have hint_full_dir : ∀ v ∈ C_all.image T.head,
      (∀ d ∈ DiskD, T.twin d ∉ DiskD → T.vert d ≠ v ∧ T.head d ≠ v) →
      ∀ d : D, T.head d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
    intro v hv hnot
    refine hint_full v hv fun hvbd => ?_
    rcases Finset.mem_image.mp hvbd with ⟨x, hxB, rfl⟩
    exact (hnot x (Finset.mem_filter.mp hxB).1 (Finset.mem_filter.mp hxB).2).1 rfl
  have hV1_sub_int : V₁ ⊆ C_all.image T.head := by
    intro v hv; obtain ⟨d, hdF, hdv⟩ := hV1_ne v hv
    have ⟨h1, h2⟩ := hV1_int v hv d hdv
    exact Finset.mem_image.mpr ⟨T.twin d, Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩,
      by unfold DartTri.head; rw [T.twin_invol]; exact hdv⟩
  have hV2_sub_int : V₂ ⊆ C_all.image T.head := by
    intro v hv; obtain ⟨d, hdF, hdv⟩ := hV2_ne v hv
    have ⟨h1, h2⟩ := hV2_int v hv d hdv
    exact Finset.mem_image.mpr ⟨T.twin d, Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩,
      by unfold DartTri.head; rw [T.twin_invol]; exact hdv⟩
  have hcut_const : ∀ α : V → ℤ, (∀ d ∈ DiskD, d ∉ C → α (T.head d) = α (T.vert d)) →
      (∃ c₁ : ℤ, ∀ v ∈ V₁, α v = c₁) ∧ (∃ c₂ : ℤ, ∀ v ∈ V₂, α v = c₂) := by
    intro α hα
    exact ⟨hV1_conn α (fun d hd => hα d (hF0sub (hCut1_sub_F0 hd))
              (fun hC => (Finset.mem_sdiff.mp hC).2 (Finset.mem_union_left _ hd))),
           hV2_conn α (fun d hd => hα d (hF0sub (hCut2_sub_F0 hd))
              (fun hC => (Finset.mem_sdiff.mp hC).2 (Finset.mem_union_right _ hd)))⟩
  -- Step 1: build `dir` via `build_dir_of_primal_H1`:
  obtain ⟨dir, hdir0, hdir_nf_r, hdir_tw_r⟩ := build_dir_of_primal_H1 G.toPlaneTri DiskD DiskD C
    hD_nf Finset.Subset.rfl hD_nf hC_sub hC_tw hC_int hH1
    (fun α hα => by
      obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => hα d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
      exact ⟨c₀, fun d hd htw => hc₀ d (Finset.mem_filter.mpr ⟨hd, htw⟩)⟩)
    (fun d hd htw => hbdry_deg6 d (Finset.mem_filter.mpr ⟨hd, htw⟩))
    hint_full_dir
    (fun α _ hα_out => by
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hcut_const α hα_out
      rw [← Finset.sum_subset (Finset.union_subset hV1_sub_int hV2_sub_int)]
      · rw [Finset.sum_union hV12_disj]
        have h1 : ∑ v ∈ V₁, α v • ((G.defc v : ℤ) : ZMod 6) = 0 := by
          rw [Finset.sum_congr rfl (fun v hv => by rw [hc₁ v hv]), ← Finset.smul_sum, ← Int.cast_sum, hV1_bal]
          simp
        have h2 : ∑ v ∈ V₂, α v • ((G.defc v : ℤ) : ZMod 6) = 0 := by
          rw [Finset.sum_congr rfl (fun v hv => by rw [hc₂ v hv]), ← Finset.smul_sum, ← Int.cast_sum, hV2_bal]
          simp
        rw [h1, h2, add_zero]
      · intro v _ hnot
        have h6 : G.deg v = 6 := by
          by_contra hne; exact hnot (Finset.mem_union.mpr (hV_exc v hne))
        simp [PlaneTri.defc, h6])
    d_bd hd_bd_D (bdryFrame d_bd).2
  have hdir_nf : ∀ d ∈ DiskD, dir (T.nextF d) = dir d + 2 := fun d hd => hdir_nf_r d (hD_reach d hd) hd
  have hdir_tw : ∀ d ∈ C, dir (T.twin d) = dir d + 3 := fun d hd => hdir_tw_r d (hD_reach d (hC_sub hd)) hd
  have hdir_bdry : ∀ d ∈ B, dir d = (bdryFrame d).2 := by
    intro d hd
    obtain ⟨w, hv, he, hfr⟩ := hcollar d hd
    have h1 := dir_walkDart_eq hD_nf hdir_nf hdir_tw (dualWalkValid_mono hColS hCcolC hv)
    rw [he, hdir0] at h1
    rw [h1, walkDevFrame_dir_indep (0, 0) (bdryFrame d_bd).1 (bdryFrame d_bd).2 w, hfr]
  -- Step 2: invoke `build_height_of_two_slits`!
  have ⟨hb_sum, h, _, hh_nf, hh_tw⟩ := build_height_of_two_slits G.toPlaneTri DiskD DiskD C dir
    hD_nf Finset.Subset.rfl hD_nf hC_sub hC_tw hC_int hH1
    (fun α hα => by
      obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => hα d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
      exact ⟨c₀, fun d hd htw => hc₀ d (Finset.mem_filter.mpr ⟨hd, htw⟩)⟩)
    (fun d hd htw => hbdry_cyc d (Finset.mem_filter.mpr ⟨hd, htw⟩))
    (fun d hd htw hhead => hCcolC (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd, htw⟩, Or.inr hhead⟩))
    hdir_nf (fun d hd _ => hd) hdir_tw
    (by rw [Finset.sum_congr rfl fun d hd => by rw [hdir_bdry d hd]]; exact hbdry_vec0)
    hint_full V₁ V₂ hV12_disj hV1_disj_bd hV2_disj_bd
    (fun v _ _ ⟨d, hdD, htwD, hhd, hdnotC⟩ => by
      have hdCut : d ∈ Cut := by
        by_contra hnot; exact hdnotC (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hdD, htwD⟩, hnot⟩)
      rcases Finset.mem_union.mp hdCut with h1 | h2
      · exact Or.inl (hhd ▸ hCut1_V (T.twin d) (hCut1_tw d h1))
      · exact Or.inr (hhd ▸ hCut2_V (T.twin d) (hCut2_tw d h2)))
    hcut_const d_bd hd_bd_D
  -- Step 3: rewrite `b₁, b₂` using `cluster_holonomy_eq_neg_sum_unitVec`!
  have hb1_eq := cluster_holonomy_eq_neg_sum_unitVec G.toPlaneTri DiskD Cut Cut₁ V₁ dir
    hD_nf hCut_tw Finset.subset_union_left hCut1_tw hV1_int
    (fun d hd => ⟨fun hv => by
        rcases Finset.mem_union.mp hd with h1 | h2
        · exact h1
        · exact absurd (hCut2_V d h2) (Finset.disjoint_left.mp hV12_disj hv),
      fun h1 => hCut1_V d h1⟩)
    hdir_nf
  have hb2_eq := cluster_holonomy_eq_neg_sum_unitVec G.toPlaneTri DiskD Cut Cut₂ V₂ dir
    hD_nf hCut_tw Finset.subset_union_right hCut2_tw hV2_int
    (fun d hd => ⟨fun hv => by
        rcases Finset.mem_union.mp hd with h1 | h2
        · exact absurd (hCut1_V d h1) (Finset.disjoint_right.mp hV12_disj hv)
        · exact h2,
      fun h2 => hCut2_V d h2⟩)
    hdir_nf
  dsimp only at hb_sum hh_nf hh_tw hb1_eq hb2_eq
  rw [hb1_eq, hb2_eq] at hb_sum
  rw [hb1_eq] at hh_nf hh_tw
  refine ⟨R, DiskD, bdryFrame, dir, h, hR2, hF0sub, hD_nf, hcard, hdir_nf, ?_, ?_, hb_sum, ?_, ?_⟩
  · intro d hd htw hn1 hn2
    exact hdir_tw d (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hd, htw⟩,
      fun hCut => by rcases Finset.mem_union.mp hCut with h1 | h2 <;> [exact hn1 h1; exact hn2 h2]⟩)
  · intro d hd htw; exact hdir_bdry d (Finset.mem_filter.mpr ⟨hd, htw⟩)
  · intro d hd; exact hh_nf d (hD_reach d hd) hd
  · intro d hd htw hn1 hn2
    have hdC : d ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hd, htw⟩,
      fun hCut => by rcases Finset.mem_union.mp hCut with h1 | h2 <;> [exact hn1 h1; exact hn2 h2]⟩
    exact hh_tw d (hD_reach d hd) hdC

end HomotopyDiskPlane

end Conjectures.ArxivProblems.TriangularMinusOneAux
