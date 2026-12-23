import Conjectures.ArxivProblems.TriangularMinusOne.GluedPlaneBigTri

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.3 (Part 3b: Dual connectivity, strict-interior vertex connectivity, PrimalH1Zero,
and HomotopyDiskPlane on GluedDart C P) of the Erdos-Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-- Dual connectivity of `bigTriGluedDarts P M`: every dart in `DiskD` is `DualReach` from `d0`! -/
lemma bigTriGlued_dual_connected {C : ContainerData} (P : PhysicalComplex C) {M : ℕ} (hM : C.k + 2 ≤ M) :
    let T := gluedDartTri P
    let DiskD := bigTriGluedDarts P M
    let C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
    ∀ d₁ ∈ DiskD, ∀ d₂ ∈ DiskD, DualReach T DiskD C_all d₁ d₂ := by
  dsimp only
  set T := gluedDartTri P
  set DiskD := bigTriGluedDarts P M
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  have hM1 : 1 ≤ M := by omega
  have hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD := fun d hd => by
    rw [mem_bigTriGluedDarts_iff] at hd ⊢
    cases d with | phys _ => trivial | ext fr _ => exact (inBigTriFace_stepNextF M fr).trans hd
  have hC_sub : C_all ⊆ DiskD := Finset.filter_subset _ _
  have hC_tw : ∀ d ∈ C_all, T.twin d ∈ C_all := fun d hd =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).2, by rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).1⟩
  set d0 : GluedDart C P := .ext (bigTriBdryFrame M 0) (bigTriBdryFrame_not_ref C hM (by omega))
  have hd0_mem : d0 ∈ DiskD := (mem_bigTriGluedDarts_iff P M d0).mpr
    ((mem_bigTriDarts M _).mp ((bigTriBdry_iff hM1 (bigTriBdryFrame M 0)).mpr ⟨⟨0, by omega⟩, rfl⟩).1)
  -- Helper: `DualReach` is transitive & symmetric:
  have htrans : ∀ {a b c : GluedDart C P}, DualReach T DiskD C_all a b → DualReach T DiskD C_all b c →
      DualReach T DiskD C_all a c := fun ⟨w1, hv1, h1⟩ ⟨w2, hv2, h2⟩ =>
    ⟨w1 ++ w2, dualWalkValid_append hv1 (h1.symm ▸ hv2), by rw [walkDart_append, h1, h2]⟩
  have hsymm : ∀ {a b : GluedDart C P}, DualReach T DiskD C_all a b → DualReach T DiskD C_all b a :=
    fun {a _} ⟨w, hv, h⟩ => ⟨revWalk w, h ▸ dualWalkValid_rev hD_nf hC_sub hC_tw hv, h ▸ walkDart_rev T a w⟩
  have hstep_nf : ∀ d ∈ DiskD, DualReach T DiskD C_all d (T.nextF d) := fun d hd =>
    ⟨[.nextF], ⟨hd, hD_nf d hd⟩, rfl⟩
  have hstep_tw : ∀ d ∈ C_all, DualReach T DiskD C_all d (T.twin d) := fun d hd =>
    ⟨[.twin], ⟨hd, (Finset.mem_filter.mp hd).2⟩, rfl⟩
  -- Step 1: every boundary dart of `BigTri(M)` is `DualReach` from `d0` (via `bigTri_collar_reach`):
  have hbdry_reach : ∀ (fr : DevFrame) (hfr : inRefFace C.isRhom C.k fr = false),
      fr ∈ bigTriDarts M → stepTwin fr ∉ bigTriDarts M →
      DualReach T DiskD C_all d0 (.ext fr hfr) := by
    intro fr hfr h1 h2
    obtain ⟨i, hi⟩ := (bigTriBdry_iff hM1 fr).mp ⟨h1, h2⟩
    obtain ⟨w, hv, hw, _⟩ := bigTri_collar_reach P hM i
    have hv_big : DualWalkValid T DiskD C_all d0 w := by
      -- `Collar ⊆ DiskD` and `C_col ⊆ C_all`:
      have hmono : ∀ (S1 S2 C1 C2 : Finset (GluedDart C P)), S1 ⊆ S2 → C1 ⊆ C2 →
          ∀ (x : GluedDart C P) (wl : List DartStep), DualWalkValid T S1 C1 x wl → DualWalkValid T S2 C2 x wl := by
        intro S1 S2 C1 C2 hS hC x wl; induction wl generalizing x with
        | nil => exact fun h => hS h
        | cons s ss ih => cases s with
          | nextF => exact fun ⟨h1, h2⟩ => ⟨hS h1, ih _ h2⟩
          | prevF => exact fun ⟨h1, h2⟩ => ⟨hS h1, ih _ h2⟩
          | twin => exact fun ⟨h1, h2⟩ => ⟨hC h1, ih _ h2⟩
      exact hmono _ _ _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _) d0 w hv
    have hdeq : (GluedDart.ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM i.isLt) : GluedDart C P) =
        .ext fr hfr := by simp only [bigTriBdryFrame, ← hi]
    exact ⟨w, hv_big, hw.trans hdeq⟩
  -- Step 2: every exterior dart `d = .ext fr hfr ∈ DiskD` reaches `d0`!
  -- First prove for upward triangles `fr = ((a, b), 0)`:
  have hup_reach : ∀ (a b : ℤ) (hbig : inBigTriFace M ((a, b), 0) = true)
      (hfr : inRefFace C.isRhom C.k ((a, b), 0) = false),
      DualReach T DiskD C_all d0 (.ext ((a, b), 0) hfr) := by
    intro a b hbig hfr
    have hbd_ab : -(M : ℤ) ≤ a ∧ -(M : ℤ) ≤ b ∧ a + b + 1 ≤ (M : ℤ) := by
      unfold inBigTriFace at hbig; rw [stepNextF_one, stepNextF_two] at hbig
      unfold inBigTri at hbig; simp [eAdd, unitVec, rotEis] at hbig; omega
    -- Helper: step upward triangle `(a, b)` to `(a - 1, b)` when both are in `BigTri(M) \ Ω_ref`:
    have hstep_left : ∀ (x y : ℤ) (hb1 : inBigTriFace M ((x, y), 0) = true)
        (hb2 : inBigTriFace M ((x - 1, y), 0) = true)
        (hn1 : inRefFace C.isRhom C.k ((x, y), 0) = false)
        (hn2 : inRefFace C.isRhom C.k ((x - 1, y), 0) = false)
        (hmid : inRefFace C.isRhom C.k ((x, y), 1) = false),
        DualReach T DiskD C_all (.ext ((x, y), 0) hn1) (.ext ((x - 1, y), 0) hn2) := by
      intro x y hb1 hb2 hn1 hn2 hmid
      have hbig_mid : inBigTriFace M ((x, y), 1) = true := by
        unfold inBigTriFace at hb1 hb2 ⊢; rw [stepNextF_one, stepNextF_two] at hb1 hb2 ⊢
        unfold inBigTri at hb1 hb2 ⊢; simp [eAdd, unitVec, rotEis] at hb1 hb2 ⊢; omega
      -- Path: `((x, y), 0)` → `.nextF, .nextF` = `((x, y+1), 4)` → `.twin` = `((x, y), 1)` → `.nextF` = `((x, y+1), 3)` → `.twin` = `((x-1, y+1), 0)`?
      -- Wait: `stepNextF ((x, y), 1) = ((x, y+1), 3)`, `stepNextF^2 ((x, y), 1) = ((x-1, y+1), 5)`, `stepTwin ((x-1, y+1), 5) = ((x, y), 2)`, `stepNextF^2 ((x, y), 2) = ((x-1, y), 0)`!
      have h1 : DualReach T DiskD C_all (.ext ((x, y), 0) hn1) (T.nextF (T.nextF (.ext ((x, y), 0) hn1))) :=
        htrans (hstep_nf _ ((mem_bigTriGluedDarts_iff P M _).mpr hb1))
               (hstep_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M _).mpr hb1)))
      have hpf1 : stepNextF (stepNextF ((x, y), 0)) = ((x, y + 1), 4) := by
        unfold stepNextF; simp [eAdd, unitVec, rotEis]
      have htw1_eq : stepTwin ((x, y + 1), 4) = ((x, y), 1) := by
        unfold stepTwin; simp [eAdd, unitVec, rotEis]
      have htw1 : T.twin (T.nextF (T.nextF (.ext ((x, y), 0) hn1))) = .ext ((x, y), 1) hmid := by
        have hnf_pf : inRefFace C.isRhom C.k (stepNextF (stepNextF ((x, y), 0))) = false := by
          rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hn1
        change gluedTwin P (.ext (stepNextF (stepNextF ((x, y), 0))) hnf_pf) = _
        have htw_nf : inRefFace C.isRhom C.k (stepTwin (stepNextF (stepNextF ((x, y), 0)))) = false := by
          rw [hpf1, htw1_eq]; exact hmid
        rw [gluedTwin_ext_int P hnf_pf htw_nf]; simp only [hpf1, htw1_eq]
      have h2 : DualReach T DiskD C_all (T.nextF (T.nextF (.ext ((x, y), 0) hn1))) (.ext ((x, y), 1) hmid) := by
        rw [← htw1]; exact hstep_tw _ (Finset.mem_filter.mpr ⟨hD_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M _).mpr hb1)),
          by rw [htw1, mem_bigTriGluedDarts_iff]; exact hbig_mid⟩)
      have h3 : DualReach T DiskD C_all (.ext ((x, y), 1) hmid) (T.nextF (T.nextF (.ext ((x, y), 1) hmid))) :=
        htrans (hstep_nf _ ((mem_bigTriGluedDarts_iff P M _).mpr hbig_mid))
               (hstep_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M _).mpr hbig_mid)))
      have hpf2 : stepNextF (stepNextF ((x, y), 1)) = ((x - 1, y + 1), 5) := by
        unfold stepNextF; simp [eAdd, unitVec, rotEis]; ring
      have htw2_eq : stepTwin ((x - 1, y + 1), 5) = ((x, y), 2) := by
        unfold stepTwin; simp [eAdd, unitVec, rotEis]
      have hstep_back : stepNextF (stepNextF ((x, y), 2)) = ((x - 1, y), 0) := by
        unfold stepNextF; simp [eAdd, unitVec, rotEis]; ring
      have hnf_2 : inRefFace C.isRhom C.k ((x, y), 2) = false := by
        rw [← inRefFace_stepNextF, ← inRefFace_stepNextF, hstep_back]; exact hn2
      have hbig_2 : inBigTriFace M ((x, y), 2) = true := by
        rw [← inBigTriFace_stepNextF, ← inBigTriFace_stepNextF, hstep_back]; exact hb2
      have htw2 : T.twin (T.nextF (T.nextF (.ext ((x, y), 1) hmid))) = .ext ((x, y), 2) hnf_2 := by
        have hnf_pf : inRefFace C.isRhom C.k (stepNextF (stepNextF ((x, y), 1))) = false := by
          rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hmid
        change gluedTwin P (.ext (stepNextF (stepNextF ((x, y), 1))) hnf_pf) = _
        have htw_nf : inRefFace C.isRhom C.k (stepTwin (stepNextF (stepNextF ((x, y), 1)))) = false := by
          rw [hpf2, htw2_eq]; exact hnf_2
        rw [gluedTwin_ext_int P hnf_pf htw_nf]; simp only [hpf2, htw2_eq]
      have h4 : DualReach T DiskD C_all (T.nextF (T.nextF (.ext ((x, y), 1) hmid))) (.ext ((x, y), 2) hnf_2) := by
        rw [← htw2]; exact hstep_tw _ (Finset.mem_filter.mpr ⟨hD_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M _).mpr hbig_mid)),
          by rw [htw2, mem_bigTriGluedDarts_iff]; exact hbig_2⟩)
      have h5 : DualReach T DiskD C_all (.ext ((x, y), 2) hnf_2) (.ext ((x - 1, y), 0) hn2) := by
        have h := htrans (hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x, y), 2) hnf_2)).mpr hbig_2))
                         (hstep_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x, y), 2) hnf_2)).mpr hbig_2)))
        have hdeq : T.nextF (T.nextF (.ext ((x, y), 2) hnf_2)) = .ext ((x - 1, y), 0) hn2 := by
          change GluedDart.ext (stepNextF (stepNextF ((x, y), 2))) _ = _; simp only [hstep_back]
        rwa [hdeq] at h
      exact htrans h1 (htrans h2 (htrans h3 (htrans h4 h5)))
    -- Similarly step `(x, y) → (x, y - 1)` when `((x + 1, y - 1), 1)` is exterior, and `(x, y) → (x + 1, y)` when `((x + 1, y), 1)` is exterior!
    have hstep_down : ∀ (x y : ℤ) (hb1 : inBigTriFace M ((x, y), 0) = true)
        (hb2 : inBigTriFace M ((x, y - 1), 0) = true)
        (hn1 : inRefFace C.isRhom C.k ((x, y), 0) = false)
        (hn2 : inRefFace C.isRhom C.k ((x, y - 1), 0) = false)
        (hmid : inRefFace C.isRhom C.k ((x + 1, y - 1), 1) = false),
        DualReach T DiskD C_all (.ext ((x, y), 0) hn1) (.ext ((x, y - 1), 0) hn2) := by
      intro x y hb1 hb2 hn1 hn2 hmid
      have hbig_mid : inBigTriFace M ((x + 1, y - 1), 1) = true := by
        unfold inBigTriFace at hb1 hb2 ⊢; rw [stepNextF_one, stepNextF_two] at hb1 hb2 ⊢
        unfold inBigTri at hb1 hb2 ⊢; simp [eAdd, unitVec, rotEis] at hb1 hb2 ⊢; omega
      have htw1_eq : stepTwin ((x, y), 0) = ((x + 1, y), 3) := by unfold stepTwin; simp [eAdd, unitVec, rotEis]
      have hnf_m1 : stepNextF ((x + 1, y - 1), 1) = ((x + 1, y), 3) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]
      have hnf_3 : inRefFace C.isRhom C.k ((x + 1, y), 3) = false := by rw [← hnf_m1, inRefFace_stepNextF]; exact hmid
      have hbig_3 : inBigTriFace M ((x + 1, y), 3) = true := by rw [← hnf_m1, inBigTriFace_stepNextF]; exact hbig_mid
      have htw1 : T.twin (.ext ((x, y), 0) hn1) = .ext ((x + 1, y), 3) hnf_3 := by
        change gluedTwin P (.ext ((x, y), 0) hn1) = _
        have htw_f : inRefFace C.isRhom C.k (stepTwin ((x, y), 0)) = false := by rw [htw1_eq]; exact hnf_3
        rw [gluedTwin_ext_int P hn1 htw_f]; simp only [htw1_eq]
      have h1 : DualReach T DiskD C_all (.ext ((x, y), 0) hn1) (.ext ((x + 1, y), 3) hnf_3) := by
        rw [← htw1]; exact hstep_tw _ (Finset.mem_filter.mpr ⟨(mem_bigTriGluedDarts_iff P M _).mpr hb1,
          by rw [htw1, mem_bigTriGluedDarts_iff]; exact hbig_3⟩)
      have h2 : DualReach T DiskD C_all (.ext ((x + 1, y), 3) hnf_3) (T.nextF (.ext ((x + 1, y), 3) hnf_3)) :=
        hstep_nf _ ((mem_bigTriGluedDarts_iff P M _).mpr hbig_3)
      have hpf2 : stepNextF ((x + 1, y), 3) = ((x, y), 5) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]
      have htw2_eq : stepTwin ((x, y), 5) = ((x + 1, y - 1), 2) := by unfold stepTwin; simp [eAdd, unitVec, rotEis]; ring
      have hsb : stepNextF (stepNextF ((x + 1, y - 1), 2)) = ((x, y - 1), 0) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]; ring
      have hnf_2 : inRefFace C.isRhom C.k ((x + 1, y - 1), 2) = false := by
        rw [← inRefFace_stepNextF, ← inRefFace_stepNextF, hsb]; exact hn2
      have hbig_2 : inBigTriFace M ((x + 1, y - 1), 2) = true := by
        rw [← inBigTriFace_stepNextF, ← inBigTriFace_stepNextF, hsb]; exact hb2
      have htw2 : T.twin (T.nextF (.ext ((x + 1, y), 3) hnf_3)) = .ext ((x + 1, y - 1), 2) hnf_2 := by
        have hnf_p : inRefFace C.isRhom C.k (stepNextF ((x + 1, y), 3)) = false := by rw [inRefFace_stepNextF]; exact hnf_3
        change gluedTwin P (.ext (stepNextF ((x + 1, y), 3)) hnf_p) = _
        have htw_f : inRefFace C.isRhom C.k (stepTwin (stepNextF ((x + 1, y), 3))) = false := by rw [hpf2, htw2_eq]; exact hnf_2
        rw [gluedTwin_ext_int P hnf_p htw_f]; simp only [hpf2, htw2_eq]
      have h3 : DualReach T DiskD C_all (T.nextF (.ext ((x + 1, y), 3) hnf_3)) (.ext ((x + 1, y - 1), 2) hnf_2) := by
        rw [← htw2]; exact hstep_tw _ (Finset.mem_filter.mpr ⟨hD_nf _ ((mem_bigTriGluedDarts_iff P M _).mpr hbig_3),
          by rw [htw2, mem_bigTriGluedDarts_iff]; exact hbig_2⟩)
      have h4 : DualReach T DiskD C_all (.ext ((x + 1, y - 1), 2) hnf_2) (.ext ((x, y - 1), 0) hn2) := by
        have h := htrans (hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x + 1, y - 1), 2) hnf_2)).mpr hbig_2))
                         (hstep_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x + 1, y - 1), 2) hnf_2)).mpr hbig_2)))
        have hdeq : T.nextF (T.nextF (.ext ((x + 1, y - 1), 2) hnf_2)) = .ext ((x, y - 1), 0) hn2 := by
          change GluedDart.ext (stepNextF (stepNextF ((x + 1, y - 1), 2))) _ = _; simp only [hsb]
        rwa [hdeq] at h
      exact htrans h1 (htrans h2 (htrans h3 h4))
    -- Note `hstep_right` is just `hsymm (hstep_left (x + 1) y ...)`!
    -- Now split by which side of `Ω_ref` the upward triangle `(a, b)` violates!
    have hzones : a < 0 ∨ (C.k : ℤ) ≤ a + b ∨ (C.isRhom = false ∧ b < 0) ∨
        (C.isRhom = true ∧ (a + b < 0 ∨ (C.k : ℤ) ≤ a)) := by
      by_contra hnot
      have htrue : inRefFace C.isRhom C.k ((a, b), 0) = true := by
        unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert
        cases hR : C.isRhom <;> (rw [hR] at hnot; simp [eAdd, unitVec, rotEis] at hnot ⊢; omega)
      rw [htrue] at hfr; cases hfr
    rcases hzones with ha_neg | hab_hi | ⟨hRf, hb_neg⟩ | ⟨hRt, hab_neg | ha_hi⟩
    · -- Zone A (`a < 0`): induct on `(a + M).toNat`, stepping left to `a = -M`!
      suffices hwalk : ∀ (n : ℕ) (x : ℤ), x < 0 → -(M : ℤ) ≤ x → x + b + 1 ≤ (M : ℤ) →
          (x + (M : ℤ)).toNat = n →
          ∀ (hb : inBigTriFace M ((x, b), 0) = true) (hn : inRefFace C.isRhom C.k ((x, b), 0) = false),
            DualReach T DiskD C_all d0 (.ext ((x, b), 0) hn) from
        hwalk (a + (M : ℤ)).toNat a ha_neg hbd_ab.1 hbd_ab.2.2 rfl hbig hfr
      intro n; induction n with
      | zero =>
        intro x hx_neg hx_ge _ h0 hb hn
        have hxM : x = -(M : ℤ) := by omega
        -- `((x, b+1), 4)` is a boundary dart on the left edge of `BigTri(M)`!
        have hpf : stepNextF (stepNextF ((x, b), 0)) = ((x, b + 1), 4) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]
        have hnf4 : inRefFace C.isRhom C.k ((x, b + 1), 4) = false := by rw [← hpf, inRefFace_stepNextF, inRefFace_stepNextF]; exact hn
        have hbig4 : ((x, b + 1), 4) ∈ bigTriDarts M := by
          rw [mem_bigTriDarts, ← hpf, inBigTriFace_stepNextF, inBigTriFace_stepNextF]; exact hb
        have htw4 : stepTwin ((x, b + 1), 4) ∉ bigTriDarts M := by
          rw [mem_bigTriDarts]; unfold inBigTriFace stepTwin; rw [stepNextF_one, stepNextF_two]
          unfold inBigTri; simp [eAdd, unitVec, rotEis]; omega
        have hr4 := hbdry_reach _ hnf4 hbig4 htw4
        have h1 : DualReach T DiskD C_all (.ext ((x, b + 1), 4) hnf4) (.ext ((x, b), 0) hn) := by
          have h := hstep_nf (.ext ((x, b + 1), 4) hnf4) ((mem_bigTriGluedDarts_iff P M _).mpr ((mem_bigTriDarts M _).mp hbig4))
          have hdeq : T.nextF (.ext ((x, b + 1), 4) hnf4) = .ext ((x, b), 0) hn := by
            change GluedDart.ext (stepNextF ((x, b + 1), 4)) _ = _
            have : stepNextF ((x, b + 1), 4) = ((x, b), 0) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]
            simp only [this]
          rwa [hdeq] at h
        exact htrans hr4 h1
      | succ n ih =>
        intro x hx_neg hx_ge hxb hsn hb hn
        have hb' : inBigTriFace M ((x - 1, b), 0) = true := by
          unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
          simp [eAdd, unitVec, rotEis]; omega
        have hn' : inRefFace C.isRhom C.k ((x - 1, b), 0) = false := by
          unfold inRefFace inRefVert; cases C.isRhom <;> simp <;> omega
        have hmid : inRefFace C.isRhom C.k ((x, b), 1) = false := by
          unfold inRefFace inRefVert; cases C.isRhom <;> simp <;> omega
        exact htrans (ih (x - 1) (by omega) (by omega) (by omega) (by omega) hb' hn')
          (hsymm (hstep_left x b hb hb' hn hn' hmid))
    · -- Zone B (`k ≤ a + b`): induct on `(M - 1 - (a + b)).toNat`, stepping right `x ↦ x + 1` to `x + b = M - 1`!
      suffices hwalk : ∀ (n : ℕ) (x : ℤ), (C.k : ℤ) ≤ x + b → -(M : ℤ) ≤ x → x + b + 1 ≤ (M : ℤ) →
          ((M : ℤ) - 1 - (x + b)).toNat = n →
          ∀ (hb : inBigTriFace M ((x, b), 0) = true) (hn : inRefFace C.isRhom C.k ((x, b), 0) = false),
            DualReach T DiskD C_all d0 (.ext ((x, b), 0) hn) from
        hwalk ((M : ℤ) - 1 - (a + b)).toNat a hab_hi hbd_ab.1 hbd_ab.2.2 rfl hbig hfr
      intro n; induction n with
      | zero =>
        intro x hx_hi _ hxb h0 hb hn
        have hxM : x + b = (M : ℤ) - 1 := by omega
        have hnf_st : stepNextF ((x, b), 0) = ((x + 1, b), 2) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]
        have hnf2 : inRefFace C.isRhom C.k ((x + 1, b), 2) = false := by rw [← hnf_st, inRefFace_stepNextF]; exact hn
        have hbig2 : ((x + 1, b), 2) ∈ bigTriDarts M := by rw [mem_bigTriDarts, ← hnf_st, inBigTriFace_stepNextF]; exact hb
        have htw2 : stepTwin ((x + 1, b), 2) ∉ bigTriDarts M := by
          rw [mem_bigTriDarts]; unfold inBigTriFace stepTwin; rw [stepNextF_one, stepNextF_two]
          unfold inBigTri; simp [eAdd, unitVec, rotEis]; omega
        have hr2 := hbdry_reach _ hnf2 hbig2 htw2
        have h1 : DualReach T DiskD C_all (.ext ((x, b), 0) hn) (.ext ((x + 1, b), 2) hnf2) := by
          have h := hstep_nf (.ext ((x, b), 0) hn) ((mem_bigTriGluedDarts_iff P M _).mpr hb)
          have hdeq : T.nextF (.ext ((x, b), 0) hn) = .ext ((x + 1, b), 2) hnf2 := by
            change GluedDart.ext (stepNextF ((x, b), 0)) _ = _; simp only [hnf_st]
          rwa [hdeq] at h
        exact htrans hr2 (hsymm h1)
      | succ n ih =>
        intro x hx_hi hx_ge hxb hsn hb hn
        have hb' : inBigTriFace M ((x + 1, b), 0) = true := by
          unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
          simp [eAdd, unitVec, rotEis]; omega
        have hn' : inRefFace C.isRhom C.k ((x + 1, b), 0) = false := by
          unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert
          cases C.isRhom <;> simp [eAdd, unitVec, rotEis] <;> omega
        have hmid : inRefFace C.isRhom C.k ((x + 1, b), 1) = false := by
          unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert
          cases C.isRhom <;> simp [eAdd, unitVec, rotEis] <;> omega
        have hback := hstep_left (x + 1) b hb' (by simpa only [add_sub_cancel_right] using hb) hn' (by simpa only [add_sub_cancel_right] using hn) hmid
        simp only [add_sub_cancel_right] at hback
        exact htrans (ih (x + 1) (by omega) (by omega) (by omega) (by omega) hb' hn') hback
    · -- Zone C1 (`isRhom = false ∧ b < 0`): step down `y ↦ y - 1` to `y = -M`!
      suffices hwalk : ∀ (n : ℕ) (y : ℤ), y < 0 → -(M : ℤ) ≤ y → a + y + 1 ≤ (M : ℤ) →
          (y + (M : ℤ)).toNat = n →
          ∀ (hb : inBigTriFace M ((a, y), 0) = true) (hn : inRefFace C.isRhom C.k ((a, y), 0) = false),
            DualReach T DiskD C_all d0 (.ext ((a, y), 0) hn) from
        hwalk (b + (M : ℤ)).toNat b hb_neg hbd_ab.2.1 hbd_ab.2.2 rfl hbig hfr
      intro n; induction n with
      | zero =>
        intro y hy_neg hy_ge _ h0 hb hn
        have hyM : y = -(M : ℤ) := by omega
        have htw0 : stepTwin ((a, y), 0) ∉ bigTriDarts M := by
          rw [mem_bigTriDarts]; unfold inBigTriFace stepTwin; rw [stepNextF_one, stepNextF_two]
          unfold inBigTri; simp [eAdd, unitVec, rotEis]; omega
        exact hbdry_reach _ hn ((mem_bigTriDarts M _).mpr hb) htw0
      | succ n ih =>
        intro y hy_neg hy_ge hay hsn hb hn
        have hb' : inBigTriFace M ((a, y - 1), 0) = true := by
          unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
          simp [eAdd, unitVec, rotEis]; omega
        have hn' : inRefFace C.isRhom C.k ((a, y - 1), 0) = false := by
          unfold inRefFace inRefVert; rw [hRf]; simp; omega
        have hmid : inRefFace C.isRhom C.k ((a + 1, y - 1), 1) = false := by
          unfold inRefFace inRefVert; rw [hRf]; simp; omega
        exact htrans (ih (y - 1) (by omega) (by omega) (by omega) (by omega) hb' hn')
          (hsymm (hstep_down a y hb hb' hn hn' hmid))
    · -- Zone C2 (`isRhom = true ∧ a + b < 0`): step down `y ↦ y - 1` to `y = -M`!
      suffices hwalk : ∀ (n : ℕ) (y : ℤ), a + y < 0 → -(M : ℤ) ≤ y → a + y + 1 ≤ (M : ℤ) →
          (y + (M : ℤ)).toNat = n →
          ∀ (hb : inBigTriFace M ((a, y), 0) = true) (hn : inRefFace C.isRhom C.k ((a, y), 0) = false),
            DualReach T DiskD C_all d0 (.ext ((a, y), 0) hn) from
        hwalk (b + (M : ℤ)).toNat b hab_neg hbd_ab.2.1 hbd_ab.2.2 rfl hbig hfr
      intro n; induction n with
      | zero =>
        intro y hy_neg hy_ge _ h0 hb hn
        have hyM : y = -(M : ℤ) := by omega
        have htw0 : stepTwin ((a, y), 0) ∉ bigTriDarts M := by
          rw [mem_bigTriDarts]; unfold inBigTriFace stepTwin; rw [stepNextF_one, stepNextF_two]
          unfold inBigTri; simp [eAdd, unitVec, rotEis]; omega
        exact hbdry_reach _ hn ((mem_bigTriDarts M _).mpr hb) htw0
      | succ n ih =>
        intro y hy_neg hy_ge hay hsn hb hn
        have hb' : inBigTriFace M ((a, y - 1), 0) = true := by
          unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
          simp [eAdd, unitVec, rotEis]; omega
        have hn' : inRefFace C.isRhom C.k ((a, y - 1), 0) = false := by
          unfold inRefFace inRefVert; rw [hRt]; simp; omega
        have hmid : inRefFace C.isRhom C.k ((a + 1, y - 1), 1) = false := by
          unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert; rw [hRt]
          simp [eAdd, unitVec, rotEis]; omega
        exact htrans (ih (y - 1) (by omega) (by omega) (by omega) (by omega) hb' hn')
          (hsymm (hstep_down a y hb hb' hn hn' hmid))
    · -- Zone D (`isRhom = true ∧ k ≤ a`): step right `x ↦ x + 1` to `x + b = M - 1`!
      suffices hwalk : ∀ (n : ℕ) (x : ℤ), (C.k : ℤ) ≤ x → -(M : ℤ) ≤ x → x + b + 1 ≤ (M : ℤ) →
          ((M : ℤ) - 1 - (x + b)).toNat = n →
          ∀ (hb : inBigTriFace M ((x, b), 0) = true) (hn : inRefFace C.isRhom C.k ((x, b), 0) = false),
            DualReach T DiskD C_all d0 (.ext ((x, b), 0) hn) from
        hwalk ((M : ℤ) - 1 - (a + b)).toNat a ha_hi hbd_ab.1 hbd_ab.2.2 rfl hbig hfr
      intro n; induction n with
      | zero =>
        intro x hx_hi _ hxb h0 hb hn
        have hxM : x + b = (M : ℤ) - 1 := by omega
        have hnf_st : stepNextF ((x, b), 0) = ((x + 1, b), 2) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]
        have hnf2 : inRefFace C.isRhom C.k ((x + 1, b), 2) = false := by rw [← hnf_st, inRefFace_stepNextF]; exact hn
        have hbig2 : ((x + 1, b), 2) ∈ bigTriDarts M := by rw [mem_bigTriDarts, ← hnf_st, inBigTriFace_stepNextF]; exact hb
        have htw2 : stepTwin ((x + 1, b), 2) ∉ bigTriDarts M := by
          rw [mem_bigTriDarts]; unfold inBigTriFace stepTwin; rw [stepNextF_one, stepNextF_two]
          unfold inBigTri; simp [eAdd, unitVec, rotEis]; omega
        have hr2 := hbdry_reach _ hnf2 hbig2 htw2
        have h1 : DualReach T DiskD C_all (.ext ((x, b), 0) hn) (.ext ((x + 1, b), 2) hnf2) := by
          have h := hstep_nf (.ext ((x, b), 0) hn) ((mem_bigTriGluedDarts_iff P M _).mpr hb)
          have hdeq : T.nextF (.ext ((x, b), 0) hn) = .ext ((x + 1, b), 2) hnf2 := by
            change GluedDart.ext (stepNextF ((x, b), 0)) _ = _; simp only [hnf_st]
          rwa [hdeq] at h
        exact htrans hr2 (hsymm h1)
      | succ n ih =>
        intro x hx_hi hx_ge hxb hsn hb hn
        have hb' : inBigTriFace M ((x + 1, b), 0) = true := by
          unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
          simp [eAdd, unitVec, rotEis]; omega
        have hn' : inRefFace C.isRhom C.k ((x + 1, b), 0) = false := by
          unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert; rw [hRt]
          simp [eAdd, unitVec, rotEis]; omega
        have hmid : inRefFace C.isRhom C.k ((x + 1, b), 1) = false := by
          unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert; rw [hRt]
          simp [eAdd, unitVec, rotEis]; omega
        have hback := hstep_left (x + 1) b hb' (by simpa only [add_sub_cancel_right] using hb) hn' (by simpa only [add_sub_cancel_right] using hn) hmid
        simp only [add_sub_cancel_right] at hback
        exact htrans (ih (x + 1) (by omega) (by omega) (by omega) (by omega) hb' hn') hback
  -- Step 3: every exterior dart `(.ext fr hfr) ∈ DiskD` reaches `d0` (upward via `hup_reach`, downward crosses 1 twin to an upward exterior neighbor!):
  have hext_reach : ∀ (fr : DevFrame) (hfr : inRefFace C.isRhom C.k fr = false),
      inBigTriFace M fr = true → DualReach T DiskD C_all d0 (.ext fr hfr) := by
    intro ⟨⟨a, b⟩, dir⟩ hfr hbig
    -- Reduce `dir` to `0` (if even) or `1` (if odd) via `stepNextF`:
    have hdown_reach : ∀ (x y : ℤ) (hb : inBigTriFace M ((x, y), 1) = true)
        (hn : inRefFace C.isRhom C.k ((x, y), 1) = false),
        DualReach T DiskD C_all d0 (.ext ((x, y), 1) hn) := by
      intro x y hb hn
      have hxy : -(M : ℤ) + 1 ≤ x ∧ -(M : ℤ) ≤ y ∧ x + y + 1 ≤ (M : ℤ) := by
        unfold inBigTriFace at hb; rw [stepNextF_one, stepNextF_two] at hb
        unfold inBigTri at hb; simp [eAdd, unitVec, rotEis] at hb; omega
      -- At least one of the 3 vertices `(x, y), (x, y+1), (x-1, y+1)` has `inRefVert = false`, hence one of the 3 upward neighbors `((x, y), 0)`, `((x-1, y), 0)`, `((x-1, y+1), 0)` is ALSO exterior!
      have hor : inRefFace C.isRhom C.k ((x, y), 0) = false ∨ inRefFace C.isRhom C.k ((x - 1, y), 0) = false := by
        unfold inRefFace at hn ⊢
        simp only [stepNextF_two] at hn ⊢
        simp only [stepNextF_one] at hn ⊢
        have h01 : (0 + 1 : Fin 6) = 1 := rfl
        have h11 : (1 + 1 : Fin 6) = 2 := rfl
        simp only [h11] at hn; simp only [h01]
        cases h1 : inRefVert C.isRhom C.k (x, y)
        · left; simp only [Bool.false_and]
        · cases h2 : inRefVert C.isRhom C.k (eAdd (x, y) (unitVec 1))
          · left; simp only [Bool.and_false]
          · have h3 : inRefVert C.isRhom C.k (eAdd (x, y) (unitVec 2)) = false := by
              cases h3' : inRefVert C.isRhom C.k (eAdd (x, y) (unitVec 2))
              · rfl
              · rw [h1, h2, h3'] at hn; cases hn
            right
            have heq : eAdd (x - 1, y) (unitVec 1) = eAdd (x, y) (unitVec 2) := by
              ext <;> simp [eAdd, unitVec, rotEis] <;> ring
            rw [heq, h3]; simp only [Bool.and_false]
      rcases hor with h_r | h_l
      · -- Cross `twin` on `((x, y), 1)` → `((x, y+1), 4)` = `nextF^2 ((x, y), 0)`!
        have hb0 : inBigTriFace M ((x, y), 0) = true := by
          unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
          simp [eAdd, unitVec, rotEis]; omega
        have htw_eq : stepTwin ((x, y), 1) = ((x, y + 1), 4) := by unfold stepTwin; simp [eAdd, unitVec, rotEis]
        have hpf : stepNextF (stepNextF ((x, y), 0)) = ((x, y + 1), 4) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]
        have hn4 : inRefFace C.isRhom C.k ((x, y + 1), 4) = false := by rw [← hpf, inRefFace_stepNextF, inRefFace_stepNextF]; exact h_r
        have hb4 : inBigTriFace M ((x, y + 1), 4) = true := by rw [← hpf, inBigTriFace_stepNextF, inBigTriFace_stepNextF]; exact hb0
        have htw : T.twin (.ext ((x, y), 1) hn) = .ext ((x, y + 1), 4) hn4 := by
          change gluedTwin P (.ext ((x, y), 1) hn) = _
          have hf : inRefFace C.isRhom C.k (stepTwin ((x, y), 1)) = false := by rw [htw_eq]; exact hn4
          rw [gluedTwin_ext_int P hn hf]; simp only [htw_eq]
        have h1 := hup_reach x y hb0 h_r
        have h2 : DualReach T DiskD C_all (.ext ((x, y), 0) h_r) (.ext ((x, y + 1), 4) hn4) := by
          have h := htrans (hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x, y), 0) h_r)).mpr hb0))
                           (hstep_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x, y), 0) h_r)).mpr hb0)))
          have hdeq : T.nextF (T.nextF (.ext ((x, y), 0) h_r)) = .ext ((x, y + 1), 4) hn4 := by
            change GluedDart.ext (stepNextF (stepNextF ((x, y), 0))) _ = _; simp only [hpf]
          rwa [hdeq] at h
        have h3 : DualReach T DiskD C_all (.ext ((x, y), 1) hn) (.ext ((x, y + 1), 4) hn4) := by
          rw [← htw]; exact hstep_tw _ (Finset.mem_filter.mpr ⟨(mem_bigTriGluedDarts_iff P M _).mpr hb,
            by rw [htw, mem_bigTriGluedDarts_iff]; exact hb4⟩)
        exact htrans (htrans h1 h2) (hsymm h3)
      · -- Cross `twin` on `nextF^2 ((x, y), 1) = ((x-1, y+1), 5)` → `((x, y), 2)` = `nextF ((x-1, y), 0)`!
        have hb0 : inBigTriFace M ((x - 1, y), 0) = true := by
          unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
          simp [eAdd, unitVec, rotEis]; omega
        have hpf1 : stepNextF (stepNextF ((x, y), 1)) = ((x - 1, y + 1), 5) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]; ring
        have htw_eq : stepTwin ((x - 1, y + 1), 5) = ((x, y), 2) := by unfold stepTwin; simp [eAdd, unitVec, rotEis]
        have hnf0 : stepNextF ((x - 1, y), 0) = ((x, y), 2) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]
        have hn2 : inRefFace C.isRhom C.k ((x, y), 2) = false := by rw [← hnf0, inRefFace_stepNextF]; exact h_l
        have hb2 : inBigTriFace M ((x, y), 2) = true := by rw [← hnf0, inBigTriFace_stepNextF]; exact hb0
        have htw : T.twin (T.nextF (T.nextF (.ext ((x, y), 1) hn))) = .ext ((x, y), 2) hn2 := by
          have hfp : inRefFace C.isRhom C.k (stepNextF (stepNextF ((x, y), 1))) = false := by
            rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hn
          change gluedTwin P (.ext (stepNextF (stepNextF ((x, y), 1))) hfp) = _
          have hft : inRefFace C.isRhom C.k (stepTwin (stepNextF (stepNextF ((x, y), 1)))) = false := by
            rw [hpf1, htw_eq]; exact hn2
          rw [gluedTwin_ext_int P hfp hft]; simp only [hpf1, htw_eq]
        have h1 := hup_reach (x - 1) y hb0 h_l
        have h2 : DualReach T DiskD C_all (.ext ((x - 1, y), 0) h_l) (.ext ((x, y), 2) hn2) := by
          have h := hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x - 1, y), 0) h_l)).mpr hb0)
          have hdeq : T.nextF (.ext ((x - 1, y), 0) h_l) = .ext ((x, y), 2) hn2 := by
            change GluedDart.ext (stepNextF ((x - 1, y), 0)) _ = _; simp only [hnf0]
          rwa [hdeq] at h
        have h3 : DualReach T DiskD C_all (.ext ((x, y), 1) hn) (.ext ((x, y), 2) hn2) := by
          have ha := htrans (hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x, y), 1) hn)).mpr hb))
                            (hstep_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x, y), 1) hn)).mpr hb)))
          have hb' : DualReach T DiskD C_all (T.nextF (T.nextF (.ext ((x, y), 1) hn))) (.ext ((x, y), 2) hn2) := by
            rw [← htw]; exact hstep_tw _ (Finset.mem_filter.mpr ⟨hD_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((x, y), 1) hn)).mpr hb)),
              by rw [htw, mem_bigTriGluedDarts_iff]; exact hb2⟩)
          exact htrans ha hb'
        exact htrans (htrans h1 h2) (hsymm h3)
    fin_cases dir
    · exact hup_reach a b hbig hfr
    · exact hdown_reach a b hbig hfr
    · -- `dir = 2`: `nextF^2 ((a, b), 2) = ((a-1, b), 0)`
      have h2 : stepNextF (stepNextF ((a, b), 2)) = ((a - 1, b), 0) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]; ring
      have hnf0 : inRefFace C.isRhom C.k ((a - 1, b), 0) = false := by rw [← h2, inRefFace_stepNextF, inRefFace_stepNextF]; exact hfr
      have hbig0 : inBigTriFace M ((a - 1, b), 0) = true := by rw [← h2, inBigTriFace_stepNextF, inBigTriFace_stepNextF]; exact hbig
      have hwalk : DualReach T DiskD C_all (.ext ((a, b), 2) hfr) (.ext ((a - 1, b), 0) hnf0) := by
        have h := htrans (hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((a, b), 2) hfr)).mpr hbig))
                         (hstep_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((a, b), 2) hfr)).mpr hbig)))
        have hdeq : T.nextF (T.nextF (.ext ((a, b), 2) hfr)) = .ext ((a - 1, b), 0) hnf0 := by
          change GluedDart.ext (stepNextF (stepNextF ((a, b), 2))) _ = _; simp only [h2]
        rwa [hdeq] at h
      exact htrans (hup_reach (a - 1) b hbig0 hnf0) (hsymm hwalk)
    · -- `dir = 3`: `nextF^2 ((a, b), 3) = ((a, b-1), 1)`
      have h2 : stepNextF (stepNextF ((a, b), 3)) = ((a, b - 1), 1) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]; ring
      have hnf1 : inRefFace C.isRhom C.k ((a, b - 1), 1) = false := by rw [← h2, inRefFace_stepNextF, inRefFace_stepNextF]; exact hfr
      have hbig1 : inBigTriFace M ((a, b - 1), 1) = true := by rw [← h2, inBigTriFace_stepNextF, inBigTriFace_stepNextF]; exact hbig
      have hwalk : DualReach T DiskD C_all (.ext ((a, b), 3) hfr) (.ext ((a, b - 1), 1) hnf1) := by
        have h := htrans (hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((a, b), 3) hfr)).mpr hbig))
                         (hstep_nf _ (hD_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((a, b), 3) hfr)).mpr hbig)))
        have hdeq : T.nextF (T.nextF (.ext ((a, b), 3) hfr)) = .ext ((a, b - 1), 1) hnf1 := by
          change GluedDart.ext (stepNextF (stepNextF ((a, b), 3))) _ = _; simp only [h2]
        rwa [hdeq] at h
      exact htrans (hdown_reach a (b - 1) hbig1 hnf1) (hsymm hwalk)
    · -- `dir = 4`: `nextF ((a, b), 4) = ((a, b-1), 0)`
      have h1 : stepNextF ((a, b), 4) = ((a, b - 1), 0) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]; ring
      have hnf0 : inRefFace C.isRhom C.k ((a, b - 1), 0) = false := by rw [← h1, inRefFace_stepNextF]; exact hfr
      have hbig0 : inBigTriFace M ((a, b - 1), 0) = true := by rw [← h1, inBigTriFace_stepNextF]; exact hbig
      have hwalk : DualReach T DiskD C_all (.ext ((a, b), 4) hfr) (.ext ((a, b - 1), 0) hnf0) := by
        have h := hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((a, b), 4) hfr)).mpr hbig)
        have hdeq : T.nextF (.ext ((a, b), 4) hfr) = .ext ((a, b - 1), 0) hnf0 := by
          change GluedDart.ext (stepNextF ((a, b), 4)) _ = _; simp only [h1]
        rwa [hdeq] at h
      exact htrans (hup_reach a (b - 1) hbig0 hnf0) (hsymm hwalk)
    · -- `dir = 5`: `nextF ((a, b), 5) = ((a+1, b-1), 1)`
      have h1 : stepNextF ((a, b), 5) = ((a + 1, b - 1), 1) := by unfold stepNextF; simp [eAdd, unitVec, rotEis]; ring
      have hnf1 : inRefFace C.isRhom C.k ((a + 1, b - 1), 1) = false := by rw [← h1, inRefFace_stepNextF]; exact hfr
      have hbig1 : inBigTriFace M ((a + 1, b - 1), 1) = true := by rw [← h1, inBigTriFace_stepNextF]; exact hbig
      have hwalk : DualReach T DiskD C_all (.ext ((a, b), 5) hfr) (.ext ((a + 1, b - 1), 1) hnf1) := by
        have h := hstep_nf _ ((mem_bigTriGluedDarts_iff P M (.ext ((a, b), 5) hfr)).mpr hbig)
        have hdeq : T.nextF (.ext ((a, b), 5) hfr) = .ext ((a + 1, b - 1), 1) hnf1 := by
          change GluedDart.ext (stepNextF ((a, b), 5)) _ = _; simp only [h1]
        rwa [hdeq] at h
      exact htrans (hdown_reach (a + 1) (b - 1) hbig1 hnf1) (hsymm hwalk)
  -- Step 4: every physical dart reaches `d0` (10-line Green's-theorem proof on `SD = unreachable physical darts`!):
  have hphys_reach : ∀ dp : PhysDart C P, DualReach T DiskD C_all d0 (.phys dp) := by
    let SD : Finset (GluedDart C P) := (physDartsFinset P).filter (fun d => ¬ DualReach T DiskD C_all d0 d)
    have hSD_empty : SD = ∅ := by
      by_contra hne
      have hSD_ne : SD.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hSD_nf : ∀ d ∈ SD, T.nextF d ∈ SD := fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨hp, hnr⟩
        obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp hp
        refine Finset.mem_filter.mpr ⟨(mem_physDartsFinset_iff P _).mpr ⟨dp.nextF, rfl⟩, fun hr => hnr ?_⟩
        exact htrans hr (hsymm (hstep_nf (.phys dp) ((mem_bigTriGluedDarts_iff P M _).mpr trivial)))
      have hSD_tw : ∀ d ∈ SD, T.twin d ∈ SD := fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨hp, hnr⟩
        obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp hp
        have htw_in : T.twin (.phys dp) ∈ DiskD := by
          by_contra hnb
          have := (bigTriGlued_bdry_iff P hM (.phys dp)).mp ⟨(mem_bigTriGluedDarts_iff P M _).mpr trivial, hnb⟩
          rcases this with ⟨_, _, h, _⟩; cases h
        have htw_nr : ¬ DualReach T DiskD C_all d0 (T.twin (.phys dp)) := fun hr => hnr
          (htrans hr (hsymm (hstep_tw (.phys dp) (Finset.mem_filter.mpr ⟨(mem_bigTriGluedDarts_iff P M _).mpr trivial, htw_in⟩))))
        cases htw_c : T.twin (.phys dp) with
        | phys dp' => exact Finset.mem_filter.mpr ⟨(mem_physDartsFinset_iff P _).mpr ⟨dp', rfl⟩, by rw [← htw_c]; exact htw_nr⟩
        | ext fr hfr =>
          exfalso; rw [htw_c] at htw_in htw_nr
          exact htw_nr (hext_reach fr hfr ((mem_bigTriGluedDarts_iff P M _).mp htw_in))
      -- Sum `det2 d = d.u 0 * d.v 1 - d.u 1 * d.v 0` over `SD`:
      let detD : GluedDart C P → ℝ := fun d => match d with
        | .phys dp => dp.u 0 * dp.v 1 - dp.u 1 * dp.v 0
        | .ext _ _ => 0
      have hsum_zero : ∑ d ∈ SD, detD d = 0 := by
        have hneg : ∑ d ∈ SD, detD d = ∑ d ∈ SD, (-detD d) := by
          calc ∑ d ∈ SD, detD d
              = ∑ d ∈ SD, detD (T.twin d) := by
                refine Finset.sum_bij (fun d _ => T.twin d) hSD_tw (fun a _ b _ h => by
                  have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
                  (fun d hd => ⟨T.twin d, hSD_tw d hd, T.twin_invol d⟩) (fun d _ => by rw [T.twin_invol])
            _ = ∑ d ∈ SD, (-detD d) := by
                refine Finset.sum_congr rfl fun d hd => ?_
                obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp (Finset.mem_filter.mp hd).1
                have htw_p := (mem_physDartsFinset_iff P (T.twin (.phys dp))).mp (Finset.mem_filter.mp (hSD_tw _ hd)).1
                obtain ⟨dp', htw_eq⟩ := htw_p
                have hnb : s(dp.u, dp.v) ∉ polyEdgeSet C.Q := by
                  intro hb; obtain ⟨i, hu, hv⟩ := (physDart_bdry_iff dp).mp hb
                  have h1 : T.twin (.phys dp) = gluedTwin P (.phys (bdryPhysDart P i)) := by
                    rw [bdryPhysDart_unique P i dp hu hv]; rfl
                  rw [gluedTwin_phys_bdry, htw_eq] at h1; cases h1
                obtain ⟨dp'', htw2, hu'', hv''⟩ := gluedTwin_phys_int P dp hnb
                change detD (gluedTwin P (.phys dp)) = -detD (.phys dp)
                rw [htw2]; dsimp only [detD]; rw [hu'', hv'']; ring
        rw [Finset.sum_neg_distrib] at hneg; linarith
      have hsum_pos : 0 < ∑ d ∈ SD, detD d := by
        have h3 : 3 * ∑ d ∈ SD, detD d = ∑ d ∈ SD, (detD d + detD (T.nextF d) + detD (T.nextF (T.nextF d))) := by
          have h1 : ∑ d ∈ SD, detD (T.nextF d) = ∑ d ∈ SD, detD d := by
            refine Finset.sum_bij (fun d _ => T.nextF d) hSD_nf (fun a _ b _ h => by
              have := congrArg (fun x => T.nextF (T.nextF x)) h; rwa [T.nextF_cube, T.nextF_cube] at this)
              (fun d hd => ⟨T.nextF (T.nextF d), hSD_nf _ (hSD_nf d hd), T.nextF_cube d⟩) (fun _ _ => rfl)
          have h2 : ∑ d ∈ SD, detD (T.nextF (T.nextF d)) = ∑ d ∈ SD, detD d := by
            refine Finset.sum_bij (fun d _ => T.nextF (T.nextF d)) (fun d hd => hSD_nf _ (hSD_nf d hd))
              (fun a _ b _ h => by have := congrArg T.nextF h; rwa [T.nextF_cube, T.nextF_cube] at this)
              (fun d hd => ⟨T.nextF d, hSD_nf d hd, T.nextF_cube d⟩) (fun _ _ => rfl)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]; ring
        have hpos_term : ∀ d ∈ SD, 0 < detD d + detD (T.nextF d) + detD (T.nextF (T.nextF d)) := by
          intro d hd
          obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp (Finset.mem_filter.mp hd).1
          have hcr := dp.hccw
          change dp.u 0 * dp.v 1 - dp.u 1 * dp.v 0 + (dp.v 0 * dp.w 1 - dp.v 1 * dp.w 0) +
            (dp.w 0 * dp.u 1 - dp.w 1 * dp.u 0) > 0
          unfold cross2 at hcr; linarith
        have := Finset.sum_pos hpos_term hSD_ne
        linarith
      linarith
    intro dp; by_contra hnr
    have : GluedDart.phys dp ∈ SD := Finset.mem_filter.mpr ⟨(mem_physDartsFinset_iff P _).mpr ⟨dp, rfl⟩, hnr⟩
    rw [hSD_empty] at this; exact Finset.notMem_empty _ this
  -- Combine Steps 3 & 4 for ANY `d₁, d₂ ∈ DiskD`!
  have hall : ∀ d ∈ DiskD, DualReach T DiskD C_all d0 d := fun d hd => by
    cases d with
    | phys dp => exact hphys_reach dp
    | ext fr hfr => exact hext_reach fr hfr ((mem_bigTriGluedDarts_iff P M _).mp hd)
  exact fun d₁ h1 d₂ h2 => htrans (hsymm (hall d₁ h1)) (hall d₂ h2)

/-- Helper: vertex reachability along strictly interior darts of `bigTriGluedDarts P M`! -/
lemma bigTriGlued_vert_and_int_connected {C : ContainerData} (P : PhysicalComplex C) {M : ℕ}
    (hM : C.k + 2 ≤ M) :
    let T := gluedDartTri P
    let DiskD := bigTriGluedDarts P M
    (∀ u ∈ DiskD.image T.vert, ∀ v ∈ DiskD.image T.vert, VertReach T DiskD u v) ∧
    (∀ u v : GluedVert C,
      (∀ d : GluedDart C P, T.vert d = u → d ∈ DiskD ∧ T.twin d ∈ DiskD) →
      (∀ d : GluedDart C P, T.vert d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD) →
      u ≠ v →
      ∃ (path : List (GluedDart C P)) (hne : path ≠ []),
        (∀ e ∈ path, e ∈ DiskD ∧ T.twin e ∈ DiskD ∧
          (∀ d : GluedDart C P, T.vert d = T.vert e → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
          (∀ d : GluedDart C P, T.vert d = T.head e → d ∈ DiskD ∧ T.twin d ∈ DiskD)) ∧
        T.vert (path.head hne) = u ∧ T.head (path.getLast hne) = v ∧
        ∀ i : Fin (path.length - 1),
          T.head (path[i.val]'(by omega)) = T.vert (path[i.val + 1]'(by omega))) := by
  dsimp only
  set T := gluedDartTri P
  set DiskD := bigTriGluedDarts P M
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  have hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD := fun d hd => by
    rw [mem_bigTriGluedDarts_iff] at hd ⊢
    cases d with | phys _ => trivial | ext fr _ => exact (inBigTriFace_stepNextF M fr).trans hd
  have hVR_trans : ∀ {a b c : GluedVert C}, VertReach T DiskD a b → VertReach T DiskD b c → VertReach T DiskD a c := by
    intro a b c h1 h2; induction h1 with
    | refl _ => exact h2
    | step_fwd hd ha hb _ ih => exact .step_fwd hd ha hb (ih h2)
    | step_bwd hd ha hb _ ih => exact .step_bwd hd ha hb (ih h2)
  have hVR_of_dual : ∀ {d₁ d₂ : GluedDart C P} {w : List DartStep},
      DualWalkValid T DiskD C_all d₁ w → walkDart T d₁ w = d₂ →
      VertReach T DiskD (T.vert d₁) (T.vert d₂) := by
    intro d₁ d₂ w hv hw
    induction w generalizing d₁ with
    | nil => subst hw; exact .refl _
    | cons s ss ih =>
      cases s with
      | nextF =>
        have h1 : VertReach T DiskD (T.vert d₁) (T.vert (T.nextF d₁)) :=
          .step_fwd hv.1 rfl (T.vert_nextF d₁).symm (.refl _)
        exact hVR_trans h1 (ih hv.2 hw)
      | prevF =>
        have h1 : VertReach T DiskD (T.vert d₁) (T.vert (T.prevF d₁)) :=
          .step_bwd (hD_nf _ (hD_nf d₁ hv.1)) (by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_cube]) rfl (.refl _)
        exact hVR_trans h1 (ih hv.2 hw)
      | twin =>
        have h1 : VertReach T DiskD (T.vert d₁) (T.vert (T.twin d₁)) :=
          .step_fwd (Finset.mem_filter.mp hv.1).1 rfl rfl (.refl _)
        exact hVR_trans h1 (ih hv.2 hw)
  have hVertConn : ∀ u ∈ DiskD.image T.vert, ∀ v ∈ DiskD.image T.vert, VertReach T DiskD u v := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨d1, hd1, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨d2, hd2, rfl⟩
    obtain ⟨w, hwv, hweq⟩ := bigTriGlued_dual_connected P hM d1 hd1 d2 hd2
    exact hVR_of_dual hwv hweq
  -- For strict-interior vertex connectivity: define strict-interior edge reachability `IntReach`
  -- along interior darts `e` whose endpoints are BOTH strict-interior!
  -- First note: if `d ∈ DiskD` has `vert d` strict-interior AND `d` is on a face with `u, v, w` where `u` is strict-interior,
  -- Wait: any strict-interior vertex `u` is either `.phys` (all in `BigTri` interior!) or `.ext (a, b)` with `-M < a ∧ -M < b ∧ a + b < M`!
  -- Simply prove EVERY strict-interior vertex has an `IntPath` to `.phys C.Q[0] _`:
  -- 1. Every physical vertex `u ∈ C.V` reaches `C.Q[0]` inside `K_phys` (using `bigTriGlued_dual_connected`? Even simpler: take a shortest walk or use `IntPath` via the SAME `SD` trick on `P.K`!).
  -- 2. Every strict-interior exterior vertex `.ext (a, b)` (`-M < a, -M < b, a + b < M`) moves in a straight Eisenstein line toward `(0, 0) = bdryEis 0` (staying strictly inside `-M < x, -M < y, x + y < M` until it hits `∂Ω_ref`, which is `.phys C.Q[i]`, then walks along `∂Q` to `C.Q[0]`!!).
  let isStrict (u : GluedVert C) : Prop :=
    ∀ d : GluedDart C P, T.vert d = u → d ∈ DiskD ∧ T.twin d ∈ DiskD
  let IntAdj (u v : GluedVert C) : Prop :=
    ∃ e : GluedDart C P, T.vert e = u ∧ T.head e = v ∧
      e ∈ DiskD ∧ T.twin e ∈ DiskD ∧ isStrict u ∧ isStrict v
  -- Inductively define `IntReach`:
  let IntPath (u v : GluedVert C) : Prop :=
    u = v ∨ ∃ (path : List (GluedDart C P)) (hne : path ≠ []),
      (∀ e ∈ path, e ∈ DiskD ∧ T.twin e ∈ DiskD ∧ isStrict (T.vert e) ∧ isStrict (T.head e)) ∧
      T.vert (path.head hne) = u ∧ T.head (path.getLast hne) = v ∧
      ∀ i : Fin (path.length - 1),
        T.head (path[i.val]'(by omega)) = T.vert (path[i.val + 1]'(by omega))
  have hIP_step : ∀ {u v : GluedVert C}, IntAdj u v → IntPath u v := fun ⟨e, hu, hv, h1, h2, h3, h4⟩ =>
    Or.inr ⟨[e], List.cons_ne_nil _ _, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact ⟨h1, h2, hu.symm ▸ h3, hv.symm ▸ h4⟩,
      hu, hv, fun i => by exfalso; have := i.isLt; simp at this⟩
  have hIP_symm : ∀ {u v : GluedVert C}, IntPath u v → IntPath v u := by
    intro u v h
    rcases h with rfl | ⟨path, hne, hall, hhd, hlast, hchain⟩
    · exact Or.inl rfl
    · right
      let rev := path.reverse.map T.twin
      have hrev_ne : rev ≠ [] := by simp [rev, hne]
      have hrev_len : rev.length = path.length := by simp [rev]
      refine ⟨rev, hrev_ne, ?_, ?_, ?_, ?_⟩
      · intro e he; rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
        have hx' := hall x (List.mem_reverse.mp hx)
        refine ⟨hx'.2.1, by rw [T.twin_invol]; exact hx'.1, hx'.2.2.2, ?_⟩
        unfold DartTri.head; rw [T.twin_invol]; exact hx'.2.2.1
      · simp only [rev, List.head_map, List.head_reverse]; exact hlast
      · simp only [rev, List.getLast_map, List.getLast_reverse]
        unfold DartTri.head; rw [T.twin_invol]; exact hhd
      · intro i
        have hi : i.val < path.length - 1 := by omega
        have hi1 : path.length - 1 - (i.val + 1) < path.length - 1 := by omega
        simp only [rev, List.getElem_map, List.getElem_reverse]
        unfold DartTri.head; rw [T.twin_invol]
        have hc := hchain ⟨path.length - 1 - (i.val + 1), hi1⟩
        have hidx1 : path.length - 1 - (i.val + 1) + 1 = path.length - 1 - i.val := by omega
        simp only [hidx1] at hc
        exact hc.symm
  have hIP_trans : ∀ {u v w : GluedVert C}, IntPath u v → IntPath v w → IntPath u w := by
    intro u v w h1 h2
    rcases h1 with rfl | ⟨p1, hne1, hall1, hhd1, hlast1, hch1⟩
    · exact h2
    · rcases h2 with rfl | ⟨p2, hne2, hall2, hhd2, hlast2, hch2⟩
      · exact Or.inr ⟨p1, hne1, hall1, hhd1, hlast1, hch1⟩
      · right
        refine ⟨p1 ++ p2, List.append_ne_nil_of_left_ne_nil hne1 _, ?_, ?_, ?_, ?_⟩
        · intro e he; rcases List.mem_append.mp he with h | h; exact hall1 e h; exact hall2 e h
        · rw [List.head_append_of_ne_nil hne1]; exact hhd1
        · rw [List.getLast_append_of_ne_nil _ hne2]; exact hlast2
        · intro i
          by_cases hlt : i.val + 1 < p1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hch1 ⟨i.val, by omega⟩
          · by_cases heq : i.val + 1 = p1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h1' : p1[i.val]'(by omega) = p1.getLast hne1 := by
                rw [List.getLast_eq_getElem]; congr 1; omega
              have hp2_pos : 0 < p2.length := List.length_pos_of_ne_nil hne2
              have h2' : p2[i.val + 1 - p1.length]'(by omega) = p2.head hne2 := by
                rw [List.head_eq_getElem_zero]; congr 1; omega
              rw [h1', h2', hlast1, hhd2]
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hch := hch2 ⟨i.val - p1.length, by have := i.isLt; simp at this; omega⟩
              have hidx : i.val - p1.length + 1 = i.val + 1 - p1.length := by omega
              simpa only [hidx] using hch
  -- Every physical vertex is `isStrict`!
  have hphys_strict : ∀ (p : Pt) (hp : p ∈ C.V), isStrict (.phys p hp) := by
    intro p hp d hd
    have hnot_bd : ¬ (d ∈ DiskD ∧ T.twin d ∉ DiskD) := by
      intro h
      obtain ⟨fr, hfr, rfl, h1, h2⟩ := (bigTriGlued_bdry_iff P hM d).mp h
      obtain ⟨i, hi⟩ := (bigTriBdry_iff (by omega) fr).mp ⟨h1, h2⟩
      -- `fr.1` is on `∂BigTri(M)`, hence `inRefVert = false`, contradicting `T.vert (.ext fr) = .phys p hp`!
      have hout : inRefVert C.isRhom C.k fr.1 = false := by
        cases h' : inRefVert C.isRhom C.k fr.1
        · rfl
        · exfalso; have hmg := inRefVert_imp_bigTri_margin C.isRhom hM h'
          rw [hi] at hmg; unfold bdryEis at hmg; dsimp only at hmg
          have hr : i.val / (3 * M) < 3 := Nat.div_lt_of_lt_mul (by have := i.isLt; omega)
          match hre : i.val / (3 * M) with
          | 0 | 1 | 2 => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hmg; omega
          | _ + 3 => exact absurd hr (by omega)
      change eisToVert C fr.1 = .phys p hp at hd
      rw [eisToVert_ext C hout] at hd; cases hd
    have hd_in : d ∈ DiskD := by
      cases d with
      | phys _ => exact (mem_bigTriGluedDarts_iff P M _).mpr trivial
      | ext fr hfr =>
        rw [mem_bigTriGluedDarts_iff]; dsimp only
        -- `T.vert (.ext fr) = .phys p hp` implies `fr.1 ∈ ∂Ω_ref`, so all 3 vertices of `fr` are within 1 of `Ω_ref`, hence in `BigTri(M)`!
        have hin : inRefVert C.isRhom C.k fr.1 = true := by
          rcases inRefFace_false_vert_fin C hfr with hf | ⟨i, hi⟩
          · change eisToVert C fr.1 = .phys p hp at hd
            rw [eisToVert_ext C hf] at hd; cases hd
          · rw [hi]; exact bdryEis_inRefVert C.isRhom (by have := C.hk; omega) (by rw [← qLen_eq_refBdryLen C]; exact i.isLt)
        have hmg := inRefVert_imp_bigTri_margin C.isRhom hM hin
        unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]
        have hok : ∀ dir : Fin 6, inBigTri M (eAdd fr.1 (unitVec dir)) = true := fun dir => by
          unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]
          fin_cases dir <;> simp [eAdd, unitVec, rotEis] <;> omega
        simp only [Bool.and_eq_true, hok, and_true]
        unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact ⟨hd_in, by_contra fun hnt => hnot_bd ⟨hd_in, hnt⟩⟩
  -- Every exterior vertex `p` with `-M < p.1 ∧ -M < p.2 ∧ p.1 + p.2 < M` is `isStrict`!
  have hext_strict_iff : ∀ (p : Eis) (hp : inRefVert C.isRhom C.k p = false),
      isStrict (.ext p hp) → -(M : ℤ) < p.1 ∧ -(M : ℤ) < p.2 ∧ p.1 + p.2 < (M : ℤ) := by
    intro p hp hs
    have hnf_all : ∀ dir : Fin 6, inRefFace C.isRhom C.k (p, dir) = false := fun dir => by
      unfold inRefFace; rw [hp]; rfl
    have h6 : ∀ dir : Fin 6, inBigTriFace M (p, dir) = true := fun dir =>
      (mem_bigTriGluedDarts_iff P M _).mp (hs (.ext (p, dir) (hnf_all dir)) (eisToVert_ext C hp)).1
    have h0 := h6 0; have h2 := h6 2; have h4 := h6 4
    unfold inBigTriFace at h0 h2 h4; rw [stepNextF_one, stepNextF_two] at h0 h2 h4
    unfold inBigTri at h0 h2 h4; simp [eAdd, unitVec, rotEis] at h0 h2 h4; omega
  have hext_strict_of : ∀ (p : Eis) (hp : inRefVert C.isRhom C.k p = false),
      -(M : ℤ) < p.1 → -(M : ℤ) < p.2 → p.1 + p.2 < (M : ℤ) → isStrict (.ext p hp) := by
    intro p hp h1 h2 h3 d hd
    cases d with
    | phys _ => cases hd
    | ext fr hfr =>
      have hfp : fr.1 = p := by
        rcases inRefFace_false_vert_fin C hfr with hf | ⟨i, hi⟩
        · change eisToVert C fr.1 = .ext p hp at hd; rw [eisToVert_ext C hf] at hd; exact GluedVert.ext.inj hd
        · change eisToVert C fr.1 = .ext p hp at hd; rw [hi, eisToVert_bdry C i] at hd; cases hd
      have hbig : inBigTriFace M fr = true := by
        unfold inBigTriFace; rw [stepNextF_one, stepNextF_two, hfp]; unfold inBigTri
        generalize fr.2 = dd; fin_cases dd <;> simp [eAdd, unitVec, rotEis] <;> omega
      have hbig_tw : inBigTriFace M (stepTwin fr) = true := by
        unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]
        have htw1 : (stepTwin fr).1 = eAdd fr.1 (unitVec fr.2) := rfl
        have htw2 : eAdd (stepTwin fr).1 (unitVec (stepTwin fr).2) = fr.1 := by
          unfold stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
        have htw3 : eAdd (stepTwin fr).1 (unitVec ((stepTwin fr).2 + 1)) = eAdd fr.1 (unitVec (fr.2 + 5)) := by
          have := stepTwin_nextF_two fr; rwa [stepNextF_two] at this
        rw [htw2, htw3, htw1, hfp]; unfold inBigTri
        generalize fr.2 = dd; fin_cases dd <;> simp [eAdd, unitVec, rotEis] <;> omega
      refine ⟨(mem_bigTriGluedDarts_iff P M _).mpr hbig, ?_⟩
      by_contra hnt
      have := (bigTriGlued_bdry_iff P hM (.ext fr hfr)).mp ⟨(mem_bigTriGluedDarts_iff P M _).mpr hbig, hnt⟩
      rcases this with ⟨fr', _, heq, _, htw_nb⟩
      rw [← GluedDart.ext.inj heq] at htw_nb
      exact htw_nb ((mem_bigTriDarts M _).mpr hbig_tw)
  -- Anchor vertex `v0 = .phys C.Q[0] _`:
  have hQ0_lt : 0 < C.Q.length := by have := C.hstar.len_ge; omega
  set v0 : GluedVert C := .phys C.Q[0] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem hQ0_lt)))
  -- Step A: every boundary vertex `.phys C.Q[i] _` has `IntPath v0 (.phys C.Q[i] _)`:
  have hbdry_ip : ∀ i : Fin C.Q.length,
      IntPath v0 (.phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt)))) := by
    rintro ⟨n, hn⟩; induction n with
    | zero => exact Or.inl rfl
    | succ m ih =>
      have h1 := ih (by omega)
      set im : Fin C.Q.length := ⟨m, by omega⟩
      have hnext : nextFin im = ⟨m + 1, hn⟩ := by ext; unfold nextFin; dsimp only [im]; exact Nat.mod_eq_of_lt hn
      have hstep : IntAdj (.phys C.Q[im] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem im.isLt))))
          (.phys C.Q[m + 1] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem hn)))) := by
        refine ⟨.phys (bdryPhysDart P im), rfl, ?_, (mem_bigTriGluedDarts_iff P M _).mpr trivial, ?_,
          hphys_strict _ _, hphys_strict _ _⟩
        · unfold DartTri.head; rw [← T.vert_nextF]; change GluedVert.phys C.Q[nextFin im] _ = _; simp only [hnext]; rfl
        · exact (hphys_strict _ _ (.phys (bdryPhysDart P im)) rfl).2
      exact hIP_trans h1 (hIP_step hstep)
  -- Step B: every physical vertex `.phys p hp` has `IntPath v0 (.phys p hp)` (via same 10-line Green's proof on unreachable physical faces!):
  have hphys_ip : ∀ (p : Pt) (hp : p ∈ C.V), IntPath v0 (.phys p hp) := by
    let SP : Finset (GluedDart C P) := (physDartsFinset P).filter (fun d => ¬ IntPath v0 (T.vert d))
    have hSP_empty : SP = ∅ := by
      by_contra hne
      have hSP_ne : SP.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hSP_nf : ∀ d ∈ SP, T.nextF d ∈ SP := fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨hp, hnr⟩
        obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp hp
        refine Finset.mem_filter.mpr ⟨(mem_physDartsFinset_iff P _).mpr ⟨dp.nextF, rfl⟩, fun hr => hnr ?_⟩
        have hadj : IntAdj (T.vert (.phys dp)) (T.vert (.phys dp.nextF)) :=
          ⟨.phys dp, rfl, (T.vert_nextF _).symm, (mem_bigTriGluedDarts_iff P M _).mpr trivial,
            (hphys_strict _ _ (.phys dp) rfl).2, hphys_strict _ _, hphys_strict _ _⟩
        exact hIP_trans hr (hIP_symm (hIP_step hadj))
      have hSP_tw : ∀ d ∈ SP, T.twin d ∈ SP := fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨hp, hnr⟩
        obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp hp
        have hnb : s(dp.u, dp.v) ∉ polyEdgeSet C.Q := fun hb => by
          obtain ⟨i, hu, _⟩ := (physDart_bdry_iff dp).mp hb
          exact hnr (by change IntPath v0 (.phys dp.u dp.u_mem); simp only [hu]; exact hbdry_ip i)
        obtain ⟨dp', htw, hu', hv'⟩ := gluedTwin_phys_int P dp hnb
        change gluedTwin P (.phys dp) ∈ SP; rw [htw]
        refine Finset.mem_filter.mpr ⟨(mem_physDartsFinset_iff P _).mpr ⟨dp', rfl⟩, fun hr => hnr ?_⟩
        have hadj : IntAdj (T.vert (.phys dp)) (T.vert (.phys dp')) :=
          ⟨.phys dp, rfl, by unfold DartTri.head; rw [← T.vert_nextF]; change GluedVert.phys dp.v _ = .phys dp'.u _; simp only [hu'],
            (mem_bigTriGluedDarts_iff P M _).mpr trivial,
            (hphys_strict _ _ (.phys dp) rfl).2, hphys_strict _ _, hphys_strict _ _⟩
        exact hIP_trans hr (hIP_symm (hIP_step hadj))
      let detD : GluedDart C P → ℝ := fun d => match d with
        | .phys dp => dp.u 0 * dp.v 1 - dp.u 1 * dp.v 0
        | .ext _ _ => 0
      have hsum_zero : ∑ d ∈ SP, detD d = 0 := by
        have hneg : ∑ d ∈ SP, detD d = ∑ d ∈ SP, (-detD d) := by
          calc ∑ d ∈ SP, detD d
              = ∑ d ∈ SP, detD (T.twin d) := by
                refine Finset.sum_bij (fun d _ => T.twin d) hSP_tw (fun a _ b _ h => by
                  have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
                  (fun d hd => ⟨T.twin d, hSP_tw d hd, T.twin_invol d⟩) (fun d _ => by rw [T.twin_invol])
            _ = ∑ d ∈ SP, (-detD d) := by
                refine Finset.sum_congr rfl fun d hd => ?_
                obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp (Finset.mem_filter.mp hd).1
                have hnb : s(dp.u, dp.v) ∉ polyEdgeSet C.Q := fun hb => by
                  obtain ⟨i, hu, _⟩ := (physDart_bdry_iff dp).mp hb
                  exact (Finset.mem_filter.mp hd).2 (by change IntPath v0 (.phys dp.u dp.u_mem); simp only [hu]; exact hbdry_ip i)
                obtain ⟨dp', htw, hu', hv'⟩ := gluedTwin_phys_int P dp hnb
                change detD (gluedTwin P (.phys dp)) = -detD (.phys dp)
                rw [htw]; dsimp only [detD]; rw [hu', hv']; ring
        rw [Finset.sum_neg_distrib] at hneg; linarith
      have hsum_pos : 0 < ∑ d ∈ SP, detD d := by
        have h3 : 3 * ∑ d ∈ SP, detD d = ∑ d ∈ SP, (detD d + detD (T.nextF d) + detD (T.nextF (T.nextF d))) := by
          have h1 : ∑ d ∈ SP, detD (T.nextF d) = ∑ d ∈ SP, detD d := by
            refine Finset.sum_bij (fun d _ => T.nextF d) hSP_nf (fun a _ b _ h => by
              have := congrArg (fun x => T.nextF (T.nextF x)) h; rwa [T.nextF_cube, T.nextF_cube] at this)
              (fun d hd => ⟨T.nextF (T.nextF d), hSP_nf _ (hSP_nf d hd), T.nextF_cube d⟩) (fun _ _ => rfl)
          have h2 : ∑ d ∈ SP, detD (T.nextF (T.nextF d)) = ∑ d ∈ SP, detD d := by
            refine Finset.sum_bij (fun d _ => T.nextF (T.nextF d)) (fun d hd => hSP_nf _ (hSP_nf d hd))
              (fun a _ b _ h => by have := congrArg T.nextF h; rwa [T.nextF_cube, T.nextF_cube] at this)
              (fun d hd => ⟨T.nextF d, hSP_nf d hd, T.nextF_cube d⟩) (fun _ _ => rfl)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]; ring
        have hpos_term : ∀ d ∈ SP, 0 < detD d + detD (T.nextF d) + detD (T.nextF (T.nextF d)) := by
          intro d hd; obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp (Finset.mem_filter.mp hd).1
          have hcr := dp.hccw
          change dp.u 0 * dp.v 1 - dp.u 1 * dp.v 0 + (dp.v 0 * dp.w 1 - dp.v 1 * dp.w 0) +
            (dp.w 0 * dp.u 1 - dp.w 1 * dp.u 0) > 0
          unfold cross2 at hcr; linarith
        linarith [Finset.sum_pos hpos_term hSP_ne]
      linarith
    intro p hp
    obtain ⟨f, hf⟩ := vertex_has_face P hp
    have hcard : (f.erase p).card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hf).2, P.K.faces_card f (Finset.mem_filter.mp hf).1]
    obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp hcard
    have hfeq : f = {p, a, b} := by rw [← Finset.insert_erase (Finset.mem_filter.mp hf).2, her]
    have hpa : p ≠ a := fun h => by subst h; have := Finset.notMem_erase p f; rw [her] at this; simp at this
    have hpb : p ≠ b := fun h => by subst h; have := Finset.notMem_erase p f; rw [her] at this; simp at this
    have hcr := P.K.faces_nondeg p a b (hfeq ▸ (Finset.mem_filter.mp hf).1) hpa hpb hab
    by_contra hnr
    rcases lt_or_gt_of_ne hcr with hneg | hpos
    · have hm : GluedDart.phys ⟨p, b, a, by convert (Finset.mem_filter.mp hf).1 using 1; rw [hfeq]; ext x; simp; tauto,
          by unfold cross2 at hneg ⊢; linarith⟩ ∈ SP :=
        Finset.mem_filter.mpr ⟨(mem_physDartsFinset_iff P _).mpr ⟨_, rfl⟩, hnr⟩
      rw [hSP_empty] at hm; exact Finset.notMem_empty _ hm
    · have hm : GluedDart.phys ⟨p, a, b, hfeq ▸ (Finset.mem_filter.mp hf).1, hpos⟩ ∈ SP :=
        Finset.mem_filter.mpr ⟨(mem_physDartsFinset_iff P _).mpr ⟨_, rfl⟩, hnr⟩
      rw [hSP_empty] at hm; exact Finset.notMem_empty _ hm
  -- Step C: every strict-interior exterior vertex `.ext (a, b) hp` reaches `v0` by stepping monotonically toward `(0, 0)` (reducing `|a| + |b|` by 1 per step, staying strictly inside `BigTri(M)`!)!
  have hext_ip : ∀ (n : ℕ) (p : Eis) (hp : inRefVert C.isRhom C.k p = false),
      -(M : ℤ) < p.1 → -(M : ℤ) < p.2 → p.1 + p.2 < (M : ℤ) →
      p.1.natAbs + p.2.natAbs = n → IntPath v0 (.ext p hp) := by
    intro n; induction n with
    | zero =>
      intro p hp _ _ _ h0
      have hp0 : p = (0, 0) := Prod.ext (by omega) (by omega)
      subst hp0; exfalso
      unfold inRefVert at hp; cases C.isRhom <;> simp at hp
    | succ n ih =>
      intro ⟨a, b⟩ hp ha hb hab hsn
      -- Choose a unit step `dir : Fin 6` so `q = (a, b) + unitVec dir` has `q.1.natAbs + q.2.natAbs < n + 1` AND `-M < q.1, -M < q.2, q.1 + q.2 < M`!
      have hstep_dir : ∃ dir : Fin 6,
          let q := eAdd (a, b) (unitVec dir)
          q.1.natAbs + q.2.natAbs = n ∧ -(M : ℤ) < q.1 ∧ -(M : ℤ) < q.2 ∧ q.1 + q.2 < (M : ℤ) := by
        have hM2 : (2 : ℤ) ≤ (M : ℤ) := by omega
        by_cases ha_pos : 0 < a
        · refine ⟨3, ?_⟩; simp [eAdd, unitVec, rotEis]; omega
        · by_cases hb_pos : 0 < b
          · refine ⟨4, ?_⟩; simp [eAdd, unitVec, rotEis]; omega
          · by_cases ha_neg : a < 0
            · refine ⟨0, ?_⟩; simp [eAdd, unitVec, rotEis]; omega
            · refine ⟨1, ?_⟩; simp [eAdd, unitVec, rotEis]; omega
      obtain ⟨dir, hq_n, hq1, hq2, hq3⟩ := hstep_dir
      set q := eAdd (a, b) (unitVec dir)
      have hnf : inRefFace C.isRhom C.k ((a, b), dir) = false := by unfold inRefFace; rw [hp]; rfl
      have hst_p : isStrict (.ext (a, b) hp) := hext_strict_of (a, b) hp ha hb hab
      have hd_in := hst_p (.ext ((a, b), dir) hnf) (eisToVert_ext C hp)
      have hhead_eq : T.head (.ext ((a, b), dir) hnf) = eisToVert C q := by
        unfold DartTri.head; rw [← T.vert_nextF]; rfl
      cases hq_ref : inRefVert C.isRhom C.k q
      · -- `q` is also exterior! Induct!
        have hst_q : isStrict (.ext q hq_ref) := hext_strict_of q hq_ref hq1 hq2 hq3
        have hq_ip : IntPath v0 (.ext q hq_ref) := ih q hq_ref hq1 hq2 hq3 hq_n
        have hadj : IntAdj (.ext (a, b) hp) (.ext q hq_ref) :=
          ⟨.ext ((a, b), dir) hnf, eisToVert_ext C hp, hhead_eq.trans (eisToVert_ext C hq_ref),
            hd_in.1, hd_in.2, hst_p, hst_q⟩
        exact hIP_trans hq_ip (hIP_symm (hIP_step hadj))
      · -- `q` is in `Ω_ref`! Since `((a, b), dir)` has `inRefFace = false`, `stepNextF ((a, b), dir)` has `inRefFace = false`, so `q` is a boundary vertex `bdryEis i`!
        have hnf2 : inRefFace C.isRhom C.k (stepNextF ((a, b), dir)) = false := by rw [inRefFace_stepNextF]; exact hnf
        rcases inRefFace_false_vert_fin C hnf2 with hf | ⟨i, hi⟩
        · change inRefVert C.isRhom C.k q = false at hf; rw [hq_ref] at hf; exact Bool.noConfusion hf
        · change q = bdryEis C.isRhom C.k i.val at hi
          have hq_v : eisToVert C q = .phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))) := by
            rw [hi]; exact eisToVert_bdry C i
          have hadj : IntAdj (.ext (a, b) hp) (.phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt)))) :=
            ⟨.ext ((a, b), dir) hnf, eisToVert_ext C hp, hhead_eq.trans hq_v,
              hd_in.1, hd_in.2, hst_p, hphys_strict _ _⟩
          exact hIP_trans (hbdry_ip i) (hIP_symm (hIP_step hadj))
  have hall_ip : ∀ u : GluedVert C, isStrict u → IntPath v0 u := fun u hu => by
    cases u with
    | phys p hp => exact hphys_ip p hp
    | ext p hp =>
      have ⟨h1, h2, h3⟩ := hext_strict_iff p hp hu
      exact hext_ip (p.1.natAbs + p.2.natAbs) p hp h1 h2 h3 rfl
  refine ⟨hVertConn, fun u v hu hv huv => ?_⟩
  rcases hIP_trans (hIP_symm (hall_ip u hu)) (hall_ip v hv) with h | ⟨path, hne, h1, h2, h3, h4⟩
  · exact absurd h huv
  · exact ⟨path, hne, h1, h2, h3, h4⟩

set_option maxHeartbeats 800000 in
/-- **Master `HomotopyDiskPlane` instance on `GluedDart C P` / `GluedVert C`!** -/
noncomputable def gluedHomotopyDiskPlane {C : ContainerData} (P : PhysicalComplex C) :
    HomotopyDiskPlane (GluedDart C P) (GluedVert C) where
  toPlaneTri := gluedPlaneTri P
  large_disk_h1 := fun F₀ => by
    -- Pick `M ≥ C.k + 4` larger than `|fr.1.1| + |fr.1.2| + 4` for all `.ext fr _ ∈ F₀`:
    let maxCoord : GluedDart C P → ℕ := fun d => match d with
      | .phys _ => 0
      | .ext fr _ => fr.1.1.natAbs + fr.1.2.natAbs + 4
    let M : ℕ := max (C.k + 4) (F₀.sup maxCoord)
    have hM_ge : C.k + 2 ≤ M := by have : C.k + 4 ≤ M := le_max_left _ _; omega
    have hM1 : 1 ≤ M := by omega
    set R := 3 * M
    set T := gluedDartTri P
    set DiskD := bigTriGluedDarts P M
    let bdryFrame : GluedDart C P → DevFrame := fun d => match d with
      | .ext fr _ => fr
      | .phys _ => ((0, 0), 0)
    set d_bd : GluedDart C P := .ext (bigTriBdryFrame M 0) (bigTriBdryFrame_not_ref C hM_ge (by omega))
    have hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD := fun d hd => by
      rw [mem_bigTriGluedDarts_iff] at hd ⊢
      cases d with | phys _ => trivial | ext fr _ => exact (inBigTriFace_stepNextF M fr).trans hd
    have hbd0 := (bigTriBdry_iff hM1 (bigTriBdryFrame M 0)).mpr ⟨⟨0, by omega⟩, rfl⟩
    have hd_bd_B : d_bd ∈ DiskD.filter (fun x => T.twin x ∉ DiskD) :=
      Finset.mem_filter.mpr ((bigTriGlued_bdry_iff P hM_ge d_bd).mpr ⟨_, _, rfl, hbd0.1, hbd0.2⟩)
    have hdual := bigTriGlued_dual_connected P hM_ge
    have ⟨hVertConn, hIntConn⟩ := bigTriGlued_vert_and_int_connected P hM_ge
    have hH1 : PrimalH1Zero T DiskD :=
      primalH1Zero_of_euler_and_connected T DiskD hD_nf
        ⟨d_bd, (Finset.mem_filter.mp hd_bd_B).1, (Finset.mem_filter.mp hd_bd_B).2⟩
        hdual hVertConn (bigTriGlued_euler P hM_ge)
    -- Helper: any vertex with `|a| + |b| + 2 ≤ M` (or `.phys`) is strictly interior in `DiskD`:
    have hstrict_of_bound : ∀ u : GluedVert C,
        (match u with | .phys _ _ => True | .ext p _ => -(M : ℤ) < p.1 ∧ -(M : ℤ) < p.2 ∧ p.1 + p.2 < (M : ℤ)) →
        ∀ e : GluedDart C P, T.vert e = u → e ∈ DiskD ∧ T.twin e ∈ DiskD := by
      intro u hu e he
      have hnot_bd : ¬ (e ∈ DiskD ∧ T.twin e ∉ DiskD) := by
        intro hb
        obtain ⟨fr, hfr, rfl, h1, h2⟩ := (bigTriGlued_bdry_iff P hM_ge e).mp hb
        obtain ⟨i, hi⟩ := (bigTriBdry_iff hM1 fr).mp ⟨h1, h2⟩
        have hv_on_bd : fr.1.1 = -(M : ℤ) ∨ fr.1.2 = -(M : ℤ) ∨ fr.1.1 + fr.1.2 = (M : ℤ) := by
          rw [hi]; unfold bdryEis; dsimp only
          have hr : i.val / R < 3 := Nat.div_lt_of_lt_mul (by have := i.isLt; omega)
          match hre : i.val / R with
          | 0 | 1 | 2 => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | _ + 3 => exact absurd hr (by omega)
        have hout : inRefVert C.isRhom C.k fr.1 = false := by
          cases h' : inRefVert C.isRhom C.k fr.1
          · rfl
          · exfalso; have hmg := inRefVert_imp_bigTri_margin C.isRhom hM_ge h'; omega
        change eisToVert C fr.1 = u at he
        rw [eisToVert_ext C hout] at he; subst he; dsimp only at hu; omega
      have he_in : e ∈ DiskD := by
        cases e with
        | phys _ => exact (mem_bigTriGluedDarts_iff P M _).mpr trivial
        | ext fr hfr =>
          rw [mem_bigTriGluedDarts_iff]; dsimp only
          rcases inRefFace_false_vert_fin C hfr with hf | ⟨i, hi⟩
          · change eisToVert C fr.1 = u at he
            rw [eisToVert_ext C hf] at he; subst he; dsimp only at hu
            unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
            generalize fr.2 = dd; fin_cases dd <;> simp [eAdd, unitVec, rotEis] <;> omega
          · have hin := bdryEis_inRefVert C.isRhom (k := C.k) (i := i.val) (by have := C.hk; omega) (by rw [← qLen_eq_refBdryLen C]; exact i.isLt)
            have hmg := inRefVert_imp_bigTri_margin C.isRhom hM_ge (hi.symm ▸ hin)
            unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
            generalize fr.2 = dd; fin_cases dd <;> simp [eAdd, unitVec, rotEis] <;> omega
      exact ⟨he_in, by_contra fun hnt => hnot_bd ⟨he_in, hnt⟩⟩
    have hF0_sub : F₀ ⊆ DiskD := by
      intro d hd
      cases d with
      | phys _ => exact (mem_bigTriGluedDarts_iff P M _).mpr trivial
      | ext fr hfr =>
        have hle : fr.1.1.natAbs + fr.1.2.natAbs + 4 ≤ M :=
          (Finset.le_sup (f := maxCoord) hd).trans (le_max_right _ _)
        rw [mem_bigTriGluedDarts_iff]; dsimp only; unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
        generalize fr.2 = dd; fin_cases dd <;> simp [eAdd, unitVec, rotEis] <;> omega
    have hsupp : ∀ d : GluedDart C P, T.vert d ∈ (gluedPlaneTri P).suppV → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
      intro d hd
      obtain ⟨p, hp, heq⟩ := (mem_gluedPhysV_iff C _).mp hd
      exact hstrict_of_bound (.phys p hp) trivial d heq
    have hF0_int : ∀ d ∈ F₀, ∀ e : GluedDart C P, (T.vert e = T.vert d ∨ T.vert e = T.head d) →
        e ∈ DiskD ∧ T.twin e ∈ DiskD := by
      intro d hd e hor
      cases d with
      | phys dp =>
        rcases hor with hv | hh
        · exact hstrict_of_bound (.phys dp.u dp.u_mem) trivial e hv
        · unfold DartTri.head at hh; rw [← T.vert_nextF] at hh; exact hstrict_of_bound (.phys dp.v dp.v_mem) trivial e hh
      | ext fr hfr =>
        have hle : fr.1.1.natAbs + fr.1.2.natAbs + 4 ≤ M :=
          (Finset.le_sup (f := maxCoord) hd).trans (le_max_right _ _)
        have hpt_ok : ∀ (q : Eis), q.1.natAbs + q.2.natAbs + 2 ≤ M →
            (inRefVert C.isRhom C.k q = false ∨ ∃ i : Fin C.Q.length, q = bdryEis C.isRhom C.k i.val) →
            ∀ e' : GluedDart C P, T.vert e' = eisToVert C q → e' ∈ DiskD ∧ T.twin e' ∈ DiskD := by
          intro q hq hcase e' he'
          rcases hcase with hf | ⟨i, rfl⟩
          · rw [eisToVert_ext C hf] at he'
            exact hstrict_of_bound (.ext q hf) (by omega) e' he'
          · rw [eisToVert_bdry C i] at he'
            exact hstrict_of_bound (.phys _ _) trivial e' he'
        rcases hor with hv | hh
        · exact hpt_ok fr.1 (by omega) (inRefFace_false_vert_fin C hfr) e hv
        · unfold DartTri.head at hh; rw [← T.vert_nextF] at hh
          have hq_le : (stepNextF fr).1.1.natAbs + (stepNextF fr).1.2.natAbs + 2 ≤ M := by
            rw [stepNextF_one]; generalize fr.2 = dd; fin_cases dd <;> simp [eAdd, unitVec, rotEis] <;> omega
          exact hpt_ok (stepNextF fr).1 hq_le (inRefFace_false_vert_fin C (by rw [inRefFace_stepNextF]; exact hfr)) e hh
    -- Boundary conditions:
    set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
    set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
    set V_bd := B.image T.vert
    have hB_img : B = Finset.univ.image (fun i : Fin (3 * R) =>
        GluedDart.ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM_ge i.isLt)) := by
      ext d; simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      rw [bigTriGlued_bdry_iff P hM_ge d]
      constructor
      · rintro ⟨fr, hfr, rfl, h1, h2⟩
        obtain ⟨i, hi⟩ := (bigTriBdry_iff hM1 fr).mp ⟨h1, h2⟩
        exact ⟨i, by simp only [bigTriBdryFrame, ← hi]⟩
      · rintro ⟨i, rfl⟩
        have hbd := (bigTriBdry_iff hM1 (bigTriBdryFrame M i.val)).mpr ⟨i, rfl⟩
        exact ⟨_, _, rfl, hbd.1, hbd.2⟩
    have hB_inj : Function.Injective (fun i : Fin (3 * R) =>
        GluedDart.ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM_ge i.isLt) : Fin (3 * R) → GluedDart C P) := by
      intro i j h
      have h1 := congrArg Prod.fst (GluedDart.ext.inj h)
      unfold bigTriBdryFrame at h1; dsimp only at h1
      have h1x := congrArg Prod.fst h1; have h1y := congrArg Prod.snd h1; dsimp only at h1x h1y
      have heq : bdryEis false (3 * M) i.val = bdryEis false (3 * M) j.val :=
        Prod.ext (by omega) (by omega)
      exact Fin.ext (bdryEis_inj false (by omega) (by unfold refBdryLen; simp only [Bool.false_eq_true, ↓reduceIte]; exact i.isLt)
        (by unfold refBdryLen; simp only [Bool.false_eq_true, ↓reduceIte]; exact j.isLt) heq)
    have hB_head : ∀ i : Fin (3 * R),
        T.head (.ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM_ge i.isLt)) =
        T.vert (.ext (bigTriBdryFrame M ((i.val + 1) % (3 * R)))
          (bigTriBdryFrame_not_ref C hM_ge (Nat.mod_lt _ (by omega)))) := by
      intro i; unfold DartTri.head; rw [← T.vert_nextF]
      change eisToVert C (stepNextF (bigTriBdryFrame M i.val)).1 = eisToVert C (bigTriBdryFrame M _).1
      congr 1; unfold bigTriBdryFrame stepNextF; dsimp only
      have hs := bdryEis_step false (by omega : 1 ≤ 3 * M) (by unfold refBdryLen; simp only [Bool.false_eq_true, ↓reduceIte]; exact i.isLt)
      have hL : refBdryLen false (3 * M) = 3 * (3 * M) := by unfold refBdryLen; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hL] at hs
      have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs; dsimp only [eAdd] at h1 h2
      exact Prod.ext (by dsimp only [eAdd, R] at h1 ⊢; omega) (by dsimp only [eAdd, R] at h2 ⊢; omega)
    have hB_ext : ∀ i : Fin (3 * R), inRefVert C.isRhom C.k (bigTriBdryFrame M i.val).1 = false := fun i => by
      cases h' : inRefVert C.isRhom C.k (bigTriBdryFrame M i.val).1
      · rfl
      · exfalso; have hmg := inRefVert_imp_bigTri_margin C.isRhom hM_ge h'
        unfold bigTriBdryFrame bdryEis at hmg; dsimp only at hmg
        have hr : i.val / (3 * M) < 3 := Nat.div_lt_of_lt_mul (by have := i.isLt; dsimp only [R] at this; omega)
        match hre : i.val / (3 * M) with
        | 0 | 1 | 2 => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hmg; omega
        | _ + 3 => exact absurd hr (by omega)
    refine ⟨R, DiskD, bdryFrame, d_bd, by omega, hF0_sub, hD_nf, hsupp, hF0_int,
      bigTriGluedDarts_card P hM_ge, hH1, hdual, hIntConn, hd_bd_B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `∀ d ∈ B, T.head d ∈ V_bd`:
      change ∀ d ∈ B, T.head d ∈ V_bd
      intro d hd; rw [hB_img] at hd; rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
      rw [hB_head i]
      exact Finset.mem_image_of_mem T.vert (by
        rw [hB_img]; exact Finset.mem_image.mpr ⟨⟨(i.val + 1) % (3 * R), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, rfl⟩)
    · -- Constant on `B`:
      change ∀ α : GluedVert C → ℤ, (∀ d ∈ B, α (T.head d) = α (T.vert d)) →
        ∃ c : ℤ, ∀ d ∈ B, α (T.vert d) = c ∧ α (T.head d) = c
      intro α hα
      refine ⟨α (T.vert d_bd), fun d hd => ?_⟩
      rw [hB_img] at hd; rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
      have hconst_i : ∀ (n : ℕ) (hn : n < 3 * R),
          α (T.vert (.ext (bigTriBdryFrame M n) (bigTriBdryFrame_not_ref C hM_ge hn))) = α (T.vert d_bd) := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hm' : m < 3 * R := by omega
          have hmem : GluedDart.ext (bigTriBdryFrame M m) (bigTriBdryFrame_not_ref C hM_ge hm') ∈ B := by
            rw [hB_img]; exact Finset.mem_image.mpr ⟨⟨m, hm'⟩, Finset.mem_univ _, rfl⟩
          have hstep := hα _ hmem
          rw [hB_head ⟨m, hm'⟩] at hstep
          have hmod : (m + 1) % (3 * R) = m + 1 := Nat.mod_eq_of_lt hm
          simp only [hmod] at hstep
          exact hstep.trans (ih hm')
      have hv1 := hconst_i i.val i.isLt
      have hmem : GluedDart.ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM_ge i.isLt) ∈ B := by
        rw [hB_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact ⟨hv1, (hα _ hmem).trans hv1⟩
    · -- `deg = 6` on `B`:
      change ∀ d ∈ B, (gluedPlaneTri P).deg (T.vert d) = 6 ∧ (gluedPlaneTri P).deg (T.head d) = 6
      intro d hd; rw [hB_img] at hd; rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
      have hdeg_i : ∀ j : Fin (3 * R),
          (gluedPlaneTri P).deg (T.vert (.ext (bigTriBdryFrame M j.val) (bigTriBdryFrame_not_ref C hM_ge j.isLt))) = 6 := by
        intro j; change gluedDeg P (eisToVert C (bigTriBdryFrame M j.val).1) = 6
        rw [eisToVert_ext C (hB_ext j)]; rfl
      exact ⟨hdeg_i i, by rw [hB_head i]; exact hdeg_i ⟨(i.val + 1) % (3 * R), Nat.mod_lt _ (by omega)⟩⟩
    · -- `∀ v ∈ C_all.image T.head, v ∉ V_bd → ∀ d, T.head d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD`:
      change ∀ v ∈ C_all.image T.head, v ∉ V_bd → ∀ d : GluedDart C P, T.head d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD
      intro v hv hnot_bd d hd
      rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      have hv_strict : ∀ x : GluedDart C P, T.vert x = T.head e → x ∈ DiskD ∧ T.twin x ∈ DiskD := by
        cases hv_c : T.head e with
        | phys p hp => exact hstrict_of_bound (.phys p hp) trivial
        | ext p hp =>
          -- `p` is a vertex of `e ∈ DiskD`, so `inBigTri M p = true`, and `v ∉ V_bd` implies `p` is NOT on `∂BigTri(M)`!
          have hp_big : inBigTri M p = true := by
            have he_in : e ∈ DiskD := (Finset.mem_filter.mp he).1
            unfold DartTri.head at hv_c; rw [← T.vert_nextF] at hv_c
            cases e with
            | phys _ => cases hv_c
            | ext fr hfr =>
              have hbig := (mem_bigTriGluedDarts_iff P M _).mp he_in
              unfold inBigTriFace at hbig; simp only [Bool.and_eq_true] at hbig
              rcases inRefFace_false_vert_fin C (by rw [inRefFace_stepNextF]; exact hfr) with hf | ⟨i, hi⟩
              · change eisToVert C (stepNextF fr).1 = .ext p hp at hv_c
                rw [eisToVert_ext C hf] at hv_c; rw [← GluedVert.ext.inj hv_c]; exact hbig.1.2
              · change eisToVert C (stepNextF fr).1 = .ext p hp at hv_c
                rw [hi, eisToVert_bdry C i] at hv_c; cases hv_c
          have hp_int : -(M : ℤ) < p.1 ∧ -(M : ℤ) < p.2 ∧ p.1 + p.2 < (M : ℤ) := by
            unfold inBigTri at hp_big; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_big
            by_contra hnot
            -- `p` lies on one of the 3 sides of `BigTri(M)`, hence `p = (bigTriBdryFrame M i).1` for some `i`, contradicting `v ∉ V_bd`!
            have hex_i : ∃ i : Fin (3 * R), p = (bigTriBdryFrame M i.val).1 := by
              have hbd_or : p.2 = -(M : ℤ) ∨ p.1 + p.2 = (M : ℤ) ∨ p.1 = -(M : ℤ) := by omega
              rcases hbd_or with h2 | h3 | h1
              · by_cases hlt : p.1 < 2 * (M : ℤ)
                · refine ⟨⟨(p.1 + M).toNat, by omega⟩, ?_⟩
                  unfold bigTriBdryFrame bdryEis; dsimp only
                  have hl : (p.1 + M).toNat < R := by omega
                  rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]; simp only [Bool.false_eq_true, ↓reduceIte]
                  ext <;> dsimp only <;> omega
                · refine ⟨⟨R, by omega⟩, ?_⟩
                  unfold bigTriBdryFrame bdryEis; dsimp only
                  rw [Nat.div_self (by omega : 0 < R), Nat.mod_self]; simp only [Bool.false_eq_true, ↓reduceIte]
                  ext <;> dsimp only <;> omega
              · by_cases hlt : p.2 < 2 * (M : ℤ)
                · refine ⟨⟨R + (p.2 + M).toNat, by omega⟩, ?_⟩
                  unfold bigTriBdryFrame bdryEis; dsimp only
                  have hl : (p.2 + M).toNat < R := by omega
                  have hdv : (R + (p.2 + M).toNat) / R = 1 := by
                    rw [show R + (p.2 + M).toNat = 1 * R + (p.2 + M).toNat by omega]; exact mul_add_div_right 1 _ R (by omega) hl
                  have hmd : (R + (p.2 + M).toNat) % R = (p.2 + M).toNat := by
                    rw [show R + (p.2 + M).toNat = 1 * R + (p.2 + M).toNat by omega]; exact mul_add_mod_right 1 _ R hl
                  rw [hdv, hmd]; simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
                · refine ⟨⟨2 * R, by omega⟩, ?_⟩
                  unfold bigTriBdryFrame bdryEis; dsimp only
                  rw [show 2 * R = 2 * R + 0 by omega, mul_add_div_right 2 0 R (by omega) (by omega),
                      mul_add_mod_right 2 0 R (by omega)]
                  simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
              · by_cases hlt : -(M : ℤ) < p.2
                · refine ⟨⟨2 * R + (2 * (M : ℤ) - p.2).toNat, by omega⟩, ?_⟩
                  unfold bigTriBdryFrame bdryEis; dsimp only
                  have hl : (2 * (M : ℤ) - p.2).toNat < R := by omega
                  have hdv : (2 * R + (2 * (M : ℤ) - p.2).toNat) / R = 2 := mul_add_div_right 2 _ R (by omega) hl
                  have hmd : (2 * R + (2 * (M : ℤ) - p.2).toNat) % R = (2 * (M : ℤ) - p.2).toNat := mul_add_mod_right 2 _ R hl
                  rw [hdv, hmd]; simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
                · refine ⟨⟨0, by omega⟩, ?_⟩
                  unfold bigTriBdryFrame bdryEis; dsimp only; simp; ext <;> dsimp only <;> omega
            obtain ⟨i, hi⟩ := hex_i
            apply hnot_bd; rw [hv_c]
            have hbi : GluedDart.ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM_ge i.isLt) ∈ B := by
              rw [hB_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
            have hveq : T.vert (.ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM_ge i.isLt)) = .ext p hp := by
              change eisToVert C (bigTriBdryFrame M i.val).1 = .ext p hp
              rw [← hi, eisToVert_ext C hp]
            exact hveq ▸ Finset.mem_image_of_mem T.vert hbi
          exact hstrict_of_bound (.ext p hp) hp_int
      have htw_pair := hv_strict (T.twin d) hd
      exact ⟨by rw [← T.twin_invol d]; exact htw_pair.2, htw_pair.1⟩
    · -- Shoelace sum `= R^2`:
      change ∑ d ∈ B, dartShoelace (bdryFrame d) = (R : ℤ) ^ 2
      have hsh := (bigTriBdry_shoelace_and_vec hM1).2.1
      have hbij : ∑ d ∈ B, dartShoelace (bdryFrame d) =
          ∑ fr ∈ (bigTriDarts M).filter (fun fr => stepTwin fr ∉ bigTriDarts M), dartShoelace fr := by
        refine Finset.sum_bij (fun d _ => bdryFrame d) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d hd; obtain ⟨fr, _, rfl, h1, h2⟩ := (bigTriGlued_bdry_iff P hM_ge d).mp (Finset.mem_filter.mp hd)
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
        · intro d1 h1 d2 h2 heq
          obtain ⟨fr1, _, rfl, _, _⟩ := (bigTriGlued_bdry_iff P hM_ge d1).mp (Finset.mem_filter.mp h1)
          obtain ⟨fr2, _, rfl, _, _⟩ := (bigTriGlued_bdry_iff P hM_ge d2).mp (Finset.mem_filter.mp h2)
          dsimp only [bdryFrame] at heq; subst heq; rfl
        · intro fr hfr; obtain ⟨i, hi⟩ := (bigTriBdry_iff hM1 fr).mp (Finset.mem_filter.mp hfr)
          have hnf := bigTriBdryFrame_not_ref C hM_ge i.isLt
          have hfeq : bigTriBdryFrame M i.val = fr := hi.symm
          exact ⟨.ext fr (hfeq ▸ hnf), Finset.mem_filter.mpr ((bigTriGlued_bdry_iff P hM_ge _).mpr
            ⟨fr, _, rfl, (Finset.mem_filter.mp hfr).1, (Finset.mem_filter.mp hfr).2⟩), rfl⟩
      rw [hbij]; exact_mod_cast hsh
    · -- `unitVec` sum `= (0, 0)`:
      change ∑ d ∈ B, unitVec (bdryFrame d).2 = (0, 0)
      have hvec := (bigTriBdry_shoelace_and_vec hM1).2.2
      have hbij : ∑ d ∈ B, unitVec (bdryFrame d).2 =
          ∑ fr ∈ (bigTriDarts M).filter (fun fr => stepTwin fr ∉ bigTriDarts M), unitVec fr.2 := by
        refine Finset.sum_bij (fun d _ => bdryFrame d) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d hd; obtain ⟨fr, _, rfl, h1, h2⟩ := (bigTriGlued_bdry_iff P hM_ge d).mp (Finset.mem_filter.mp hd)
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
        · intro d1 h1 d2 h2 heq
          obtain ⟨fr1, _, rfl, _, _⟩ := (bigTriGlued_bdry_iff P hM_ge d1).mp (Finset.mem_filter.mp h1)
          obtain ⟨fr2, _, rfl, _, _⟩ := (bigTriGlued_bdry_iff P hM_ge d2).mp (Finset.mem_filter.mp h2)
          dsimp only [bdryFrame] at heq; subst heq; rfl
        · intro fr hfr; obtain ⟨i, hi⟩ := (bigTriBdry_iff hM1 fr).mp (Finset.mem_filter.mp hfr)
          have hnf := bigTriBdryFrame_not_ref C hM_ge i.isLt
          have hfeq : bigTriBdryFrame M i.val = fr := hi.symm
          exact ⟨.ext fr (hfeq ▸ hnf), Finset.mem_filter.mpr ((bigTriGlued_bdry_iff P hM_ge _).mpr
            ⟨fr, _, rfl, (Finset.mem_filter.mp hfr).1, (Finset.mem_filter.mp hfr).2⟩), rfl⟩
      rw [hbij]; exact hvec
    · -- Flat collar walk from `d_bd` to every `d ∈ B`:
      change ∀ d ∈ B, ∃ w : List DartStep,
        DualWalkValid T (DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd))
          (C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)) d_bd w ∧
        walkDart T d_bd w = d ∧ walkDevFrame (bdryFrame d_bd) w = bdryFrame d
      intro d hd; rw [hB_img] at hd; rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
      exact bigTri_collar_reach P hM_ge i

end Conjectures.ArxivProblems.TriangularMinusOneAux
