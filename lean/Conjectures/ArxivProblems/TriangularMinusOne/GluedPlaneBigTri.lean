import Conjectures.ArxivProblems.TriangularMinusOne.GluedPlaneWeight
import Conjectures.ArxivProblems.TriangularMinusOne.PrimalH1Linear

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.3 (Part 3: Enclosing `BigTri(M)` disk `bigTriGluedDarts`, Euler characteristic `1`,
dual connectivity, strict-interior vertex connectivity, flat collar walks, `PrimalH1Zero`,
and the `HomotopyDiskPlane` instance on `GluedDart C P`) of the Erdős–Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Part 1: Finite dart complex `bigTriGluedDarts P M` and exact cardinalities -/

private lemma one_le_Tnum (n : ℕ) : 1 ≤ Tnum n := by
  have h := two_mul_Tnum n
  have : 2 ≤ (n + 1) * (n + 2) := by nlinarith
  omega

private lemma faceRepDart_ex {C : ContainerData} (P : PhysicalComplex C) (f : Finset Pt)
    (hf : f ∈ P.K.faces) :
    ∃ dp : PhysDart C P, ({dp.u, dp.v, dp.w} : Finset Pt) = f := by
  obtain ⟨a, b, c, hab, hac, hbc, hfeq⟩ := Finset.card_eq_three.mp (P.K.faces_card f hf)
  have hcr := P.K.faces_nondeg a b c (hfeq ▸ hf) hab hac hbc
  rcases lt_or_gt_of_ne hcr with hneg | hpos
  · have hfeq' : ({a, c, b} : Finset Pt) = f := by rw [hfeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ⟨⟨a, c, b, hfeq'.symm ▸ hf, by unfold cross2 at hneg ⊢; linarith⟩, hfeq'⟩
  · exact ⟨⟨a, b, c, hfeq ▸ hf, hpos⟩, hfeq.symm⟩

/-- Canonical CCW representative dart for each physical face `f ∈ P.K.faces`. -/
noncomputable def faceRepDart {C : ContainerData} (P : PhysicalComplex C) (f : Finset Pt)
    (hf : f ∈ P.K.faces) : PhysDart C P :=
  (faceRepDart_ex P f hf).choose

private lemma faceRepDart_face {C : ContainerData} (P : PhysicalComplex C) (f : Finset Pt)
    (hf : f ∈ P.K.faces) :
    ({(faceRepDart P f hf).u, (faceRepDart P f hf).v, (faceRepDart P f hf).w} : Finset Pt) = f :=
  (faceRepDart_ex P f hf).choose_spec

/-- All `3 * P.K.faces.card` physical darts as a `Finset (GluedDart C P)`. -/
noncomputable def physDartsFinset {C : ContainerData} (P : PhysicalComplex C) :
    Finset (GluedDart C P) :=
  P.K.faces.attach.biUnion (fun f =>
    let dp := faceRepDart P f.1 f.2
    {.phys dp, .phys dp.nextF, .phys dp.nextF.nextF})

lemma mem_physDartsFinset_iff {C : ContainerData} (P : PhysicalComplex C) (d : GluedDart C P) :
    d ∈ physDartsFinset P ↔ ∃ dp : PhysDart C P, d = .phys dp := by
  unfold physDartsFinset
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨f, hf, h | h | h⟩ <;> exact ⟨_, h⟩
  · rintro ⟨dp, rfl⟩
    refine ⟨{dp.u, dp.v, dp.w}, dp.hface, ?_⟩
    set r := faceRepDart P {dp.u, dp.v, dp.w} dp.hface
    have hrf : ({r.u, r.v, r.w} : Finset Pt) = {dp.u, dp.v, dp.w} :=
      faceRepDart_face P {dp.u, dp.v, dp.w} dp.hface
    -- `dp.u ∈ {r.u, r.v, r.w}` splits into 3 cases; in each, CCW orientation forces equality!
    have hdu : dp.u ∈ ({r.u, r.v, r.w} : Finset Pt) := by rw [hrf]; simp
    have hdv : dp.v ∈ ({r.u, r.v, r.w} : Finset Pt) := by rw [hrf]; simp
    have hdw : dp.w ∈ ({r.u, r.v, r.w} : Finset Pt) := by rw [hrf]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdu hdv hdw
    have hcr_dp := dp.hccw; have hcr_r := r.hccw
    rcases hdu with hu | hu | hu <;> rcases hdv with hv | hv | hv <;> rcases hdw with hw | hw | hw
    all_goals try (exfalso; rw [hu, hv] at hcr_dp; unfold cross2 at hcr_dp; linarith)
    all_goals try (exfalso; rw [hu, hw] at hcr_dp; unfold cross2 at hcr_dp; linarith)
    all_goals try (exfalso; rw [hv, hw] at hcr_dp; unfold cross2 at hcr_dp; linarith)
    all_goals try (exfalso; rw [hu, hv, hw] at hcr_dp; unfold cross2 at hcr_dp hcr_r; linarith)
    · left; congr 1; exact PhysDart.ext hu hv hw
    · right; left; congr 1; exact PhysDart.ext hu hv hw
    · right; right; congr 1; exact PhysDart.ext hu hv hw

lemma physDartsFinset_card {C : ContainerData} (P : PhysicalComplex C) :
    (physDartsFinset P).card = 3 * P.K.faces.card := by
  unfold physDartsFinset
  rw [Finset.card_biUnion]
  · have h3 : ∀ f ∈ P.K.faces.attach,
        ({GluedDart.phys (faceRepDart P f.1 f.2),
          GluedDart.phys (faceRepDart P f.1 f.2).nextF,
          GluedDart.phys (faceRepDart P f.1 f.2).nextF.nextF} : Finset (GluedDart C P)).card = 3 := by
      intro f _
      set r := faceRepDart P f.1 f.2
      have h12 : (GluedDart.phys r : GluedDart C P) ≠ .phys r.nextF := fun h => r.nextF_ne (GluedDart.phys.inj h).symm
      have h13 : (GluedDart.phys r : GluedDart C P) ≠ .phys r.nextF.nextF := fun h =>
        r.nextF_ne (by have := congrArg PhysDart.nextF (GluedDart.phys.inj h); rwa [r.nextF_cube] at this)
      have h23 : (GluedDart.phys r.nextF : GluedDart C P) ≠ .phys r.nextF.nextF := fun h =>
        r.nextF.nextF_ne (GluedDart.phys.inj h).symm
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
  · intro f1 _ f2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro d h1 h2
    have hface_eq : ∀ x : PhysDart C P,
        x ∈ ({faceRepDart P f1.1 f1.2, (faceRepDart P f1.1 f1.2).nextF,
              (faceRepDart P f1.1 f1.2).nextF.nextF} : Finset (PhysDart C P)) →
        ({x.u, x.v, x.w} : Finset Pt) = f1.1 := by
      intro x hx
      have hrf1 := faceRepDart_face P f1.1 f1.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hrf1
      · convert hrf1 using 1; ext z; simp [PhysDart.nextF]; tauto
      · convert hrf1 using 1; ext z; simp [PhysDart.nextF]; tauto
    have hrf2 := faceRepDart_face P f2.1 f2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    cases d with
    | ext _ _ => rcases h1 with h | h | h <;> cases h
    | phys dp =>
      have hf1 : ({dp.u, dp.v, dp.w} : Finset Pt) = f1.1 := by
        apply hface_eq dp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h1 with h | h | h <;> [left; (right; left); (right; right)] <;> exact GluedDart.phys.inj h
      have hf2 : ({dp.u, dp.v, dp.w} : Finset Pt) = f2.1 := by
        rcases h2 with h | h | h
        · rw [GluedDart.phys.inj h]; exact hrf2
        · rw [GluedDart.phys.inj h]; convert hrf2 using 1; ext z; simp [PhysDart.nextF]; tauto
        · rw [GluedDart.phys.inj h]; convert hrf2 using 1; ext z; simp [PhysDart.nextF]; tauto
      exact hne (Subtype.ext (hf1.symm.trans hf2))

/-- Exterior darts of `BigTri(M)` (i.e. `inBigTriFace M fr = true` and `inRefFace = false`). -/
noncomputable def extBigTriDarts {C : ContainerData} (P : PhysicalComplex C) (M : ℕ) :
    Finset (GluedDart C P) :=
  ((bigTriDarts M).filter (fun fr => inRefFace C.isRhom C.k fr = false)).attach.image
    (fun x => GluedDart.ext x.1 ((Finset.mem_filter (s := bigTriDarts M)).mp x.2).2)

lemma mem_extBigTriDarts_iff {C : ContainerData} (P : PhysicalComplex C) (M : ℕ) (d : GluedDart C P) :
    d ∈ extBigTriDarts P M ↔ ∃ (fr : DevFrame) (hfr : inRefFace C.isRhom C.k fr = false),
      d = .ext fr hfr ∧ inBigTriFace M fr = true := by
  unfold extBigTriDarts
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter, mem_bigTriDarts]
  constructor
  · rintro ⟨fr, ⟨hbig, hnf⟩, rfl⟩; exact ⟨fr, hnf, rfl, hbig⟩
  · rintro ⟨fr, hnf, rfl, hbig⟩; exact ⟨fr, ⟨hbig, hnf⟩, rfl⟩

/-- Combined enclosing glued disk `bigTriGluedDarts P M = physDartsFinset P ∪ extBigTriDarts P M`. -/
noncomputable def bigTriGluedDarts {C : ContainerData} (P : PhysicalComplex C) (M : ℕ) :
    Finset (GluedDart C P) :=
  physDartsFinset P ∪ extBigTriDarts P M

lemma mem_bigTriGluedDarts_iff {C : ContainerData} (P : PhysicalComplex C) (M : ℕ) (d : GluedDart C P) :
    d ∈ bigTriGluedDarts P M ↔
      match d with
      | .phys _ => True
      | .ext fr _ => inBigTriFace M fr = true := by
  unfold bigTriGluedDarts
  rw [Finset.mem_union, mem_physDartsFinset_iff, mem_extBigTriDarts_iff]
  cases d with
  | phys dp => simp
  | ext fr hfr =>
    dsimp only
    constructor
    · rintro (⟨_, h⟩ | ⟨fr', _, h, hbig⟩)
      · cases h
      · rw [GluedDart.ext.inj h]; exact hbig
    · intro hbig; exact Or.inr ⟨fr, hfr, rfl, hbig⟩

/-- Exact physical face count: `P.K.faces.card = (if C.isRhom then 2 * C.k^2 else C.k^2) - 2`. -/
lemma phys_faces_card_eq {C : ContainerData} (P : PhysicalComplex C) :
    P.K.faces.card + 2 = if C.isRhom then 2 * C.k ^ 2 else C.k ^ 2 := by
  have heul := physical_disk_euler P
  have hVc := C.hV_card
  have hQ := qLen_eq_refBdryLen C
  have hk := C.hk
  suffices hR : ((P.K.faces.card + 2 : ℕ) : ℝ) = ((if C.isRhom then 2 * C.k ^ 2 else C.k ^ 2 : ℕ) : ℝ) by
    exact_mod_cast hR
  cases hR : C.isRhom
  · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hVc hQ ⊢
    unfold refBdryLen at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    have hT : (2 : ℝ) * (Tnum C.k : ℝ) = ((C.k : ℝ) + 1) * ((C.k : ℝ) + 2) := by
      have h2 := two_mul_Tnum C.k
      have h2r : (2 : ℝ) * (Tnum C.k : ℝ) = (((C.k + 1) * (C.k + 2) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2r; exact h2r
    have hT1 : 1 ≤ Tnum C.k := one_le_Tnum C.k
    have hVr : (C.V.card : ℝ) = (Tnum C.k : ℝ) - 1 := by rw [hVc, Nat.cast_sub hT1]; simp
    have hQr : (C.Q.length : ℝ) = 3 * (C.k : ℝ) := by rw [hQ]; push_cast; ring
    push_cast; linarith
  · simp only [hR, ↓reduceIte] at hVc hQ ⊢
    unfold refBdryLen at hQ; simp only [↓reduceIte] at hQ
    have h1 : 1 ≤ (C.k + 1) ^ 2 := by nlinarith
    have hVr : (C.V.card : ℝ) = ((C.k : ℝ) + 1) ^ 2 - 1 := by rw [hVc, Nat.cast_sub h1]; push_cast; ring
    have hQr : (C.Q.length : ℝ) = 4 * (C.k : ℝ) := by rw [hQ]; push_cast; ring
    push_cast; linarith

/-- Exact cardinality of `bigTriGluedDarts P M`: `3 * ((3 * M)^2 - 2)` for `M ≥ C.k + 2`. -/
lemma bigTriGluedDarts_card {C : ContainerData} (P : PhysicalComplex C) {M : ℕ} (hM : C.k + 2 ≤ M) :
    (bigTriGluedDarts P M).card = 3 * ((3 * M) ^ 2 - 2) := by
  have hdisj : Disjoint (physDartsFinset P) (extBigTriDarts P M) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨dp, rfl⟩ := (mem_physDartsFinset_iff P d).mp h1
    obtain ⟨fr, hfr, h, _⟩ := (mem_extBigTriDarts_iff P M (.phys dp)).mp h2
    cases h
  have hsub : refDartsFinset C.isRhom C.k ⊆ bigTriDarts M := by
    intro fr hfr
    rw [mem_refDartsFinset] at hfr; rw [mem_bigTriDarts]
    unfold inRefFace at hfr; simp only [Bool.and_eq_true] at hfr
    unfold inBigTriFace
    have h1 := inRefVert_imp_bigTri_margin C.isRhom hM hfr.1.1
    have h2 := inRefVert_imp_bigTri_margin C.isRhom hM hfr.1.2
    have h3 := inRefVert_imp_bigTri_margin C.isRhom hM hfr.2
    unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hext_card : (extBigTriDarts P M).card = (bigTriDarts M).card - (refDartsFinset C.isRhom C.k).card := by
    unfold extBigTriDarts
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (GluedDart.ext.inj h)), Finset.card_attach]
    have hfilt : (bigTriDarts M).filter (fun fr => inRefFace C.isRhom C.k fr = false) =
        bigTriDarts M \ refDartsFinset C.isRhom C.k := by
      ext fr; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_refDartsFinset, Bool.not_eq_true]
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  unfold bigTriGluedDarts
  rw [Finset.card_union_of_disjoint hdisj, physDartsFinset_card, hext_card,
      bigTriDarts_card, refDartsFinset_card]
  have hpf := phys_faces_card_eq P
  have hM2 : 2 ≤ (3 * M) ^ 2 := by nlinarith
  have href_le : (if C.isRhom then 2 * C.k ^ 2 else C.k ^ 2) ≤ (3 * M) ^ 2 := by
    cases C.isRhom <;> simp <;> nlinarith
  omega

/-- Exact boundary darts of `bigTriGluedDarts P M` (`twin ∉ DiskD`) coincide with the `3 * (3M)`
outer boundary darts of `BigTri(M)`. -/
lemma bigTriGlued_bdry_iff {C : ContainerData} (P : PhysicalComplex C) {M : ℕ} (hM : C.k + 2 ≤ M)
    (d : GluedDart C P) :
    (d ∈ bigTriGluedDarts P M ∧ (gluedDartTri P).twin d ∉ bigTriGluedDarts P M) ↔
      ∃ (fr : DevFrame) (hfr : inRefFace C.isRhom C.k fr = false),
        d = .ext fr hfr ∧ fr ∈ bigTriDarts M ∧ stepTwin fr ∉ bigTriDarts M := by
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  cases d with
  | phys dp =>
    constructor
    · rintro ⟨_, hnot⟩; exfalso; apply hnot
      change gluedTwin P (.phys dp) ∈ bigTriGluedDarts P M
      by_cases hb : s(dp.u, dp.v) ∈ polyEdgeSet C.Q
      · obtain ⟨i, hu, hv⟩ := (physDart_bdry_iff dp).mp hb
        rw [bdryPhysDart_unique P i dp hu hv, gluedTwin_phys_bdry, mem_bigTriGluedDarts_iff]
        dsimp only
        -- Every `extBdryDart i` has tail `bdryEis (next i)` in `Ω_ref`, so all 3 vertices lie within distance 1 of `Ω_ref`, hence in `BigTri(M)`!
        unfold inBigTriFace
        rw [stepNextF_one, stepNextF_two]
        have htail : inRefVert C.isRhom C.k (extBdryDart C.isRhom C.k i.val).1 = true := by
          unfold extBdryDart stepTwin; dsimp only
          rw [bdryEis_step C.isRhom hk1 (by rw [← qLen_eq_refBdryLen C]; exact i.isLt)]
          exact bdryEis_inRefVert C.isRhom hk1 (Nat.mod_lt _ (by rw [← qLen_eq_refBdryLen C]; exact i.pos))
        have hmg := inRefVert_imp_bigTri_margin C.isRhom hM htail
        have hstep_ok : ∀ dir : Fin 6, inBigTri M (eAdd (extBdryDart C.isRhom C.k i.val).1 (unitVec dir)) = true := fun dir => by
          unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]
          fin_cases dir <;> simp [eAdd, unitVec, rotEis] <;> omega
        simp only [Bool.and_eq_true, hstep_ok, and_true]
        unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      · obtain ⟨dp', htw, _, _⟩ := gluedTwin_phys_int P dp hb
        rw [htw, mem_bigTriGluedDarts_iff]; trivial
    · rintro ⟨_, _, h, _⟩; cases h
  | ext fr hfr =>
    rw [mem_bigTriGluedDarts_iff]; dsimp only; simp only [mem_bigTriDarts]
    constructor
    · rintro ⟨hbig, hnot⟩
      refine ⟨fr, hfr, rfl, hbig, fun htw_big => hnot ?_⟩
      change gluedTwin P (.ext fr hfr) ∈ bigTriGluedDarts P M
      by_cases htw_f : inRefFace C.isRhom C.k (stepTwin fr) = false
      · rw [gluedTwin_ext_int P hfr htw_f, mem_bigTriGluedDarts_iff]; exact htw_big
      · have htw_t : inRefFace C.isRhom C.k (stepTwin fr) = true := by
          cases h : inRefFace C.isRhom C.k (stepTwin fr) <;> simp_all
        obtain ⟨i, hi⟩ := (inRefFace_extBdry_iff C.isRhom hk1 fr).mp ⟨hfr, htw_t⟩
        have hi' : i.val < C.Q.length := by rw [qLen_eq_refBdryLen C]; exact i.isLt
        have hdeq : (GluedDart.ext fr hfr : GluedDart C P) = .ext (extBdryDart C.isRhom C.k i.val) (hi ▸ hfr) := by simp only [hi]
        rw [hdeq, gluedTwin_ext_bdry P ⟨i.val, hi'⟩ _, mem_bigTriGluedDarts_iff]; trivial
    · rintro ⟨fr', hfr', heq, hbig, htw_nb⟩
      have hfeq := GluedDart.ext.inj heq; subst hfeq
      refine ⟨hbig, ?_⟩
      -- Since `stepTwin fr ∉ bigTriDarts M`, `stepTwin fr` CANNOT be in `Ω_ref` (as `refDarts ⊆ bigTriDarts M`), so `twin` is `.ext (stepTwin fr)`!
      have htw_f : inRefFace C.isRhom C.k (stepTwin fr) = false := by
        cases h : inRefFace C.isRhom C.k (stepTwin fr)
        · rfl
        · exfalso; apply htw_nb
          unfold inRefFace at h; simp only [Bool.and_eq_true] at h
          have h1 := inRefVert_imp_bigTri_margin C.isRhom hM h.1.1
          have h2 := inRefVert_imp_bigTri_margin C.isRhom hM h.1.2
          have h3 := inRefVert_imp_bigTri_margin C.isRhom hM h.2
          unfold inBigTriFace inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      change gluedTwin P (.ext fr hfr) ∉ bigTriGluedDarts P M
      rw [gluedTwin_ext_int P hfr htw_f, mem_bigTriGluedDarts_iff]
      exact htw_nb

/-- Exact Euler characteristic `|V_D| - |E_D| + |F_D| = 1` of `bigTriGluedDarts P M`. -/
lemma bigTriGlued_euler {C : ContainerData} (P : PhysicalComplex C) {M : ℕ} (hM : C.k + 2 ≤ M) :
    let T := gluedDartTri P
    let DiskD := bigTriGluedDarts P M
    ((DiskD.image T.vert).card : ℤ) -
    ((DiskD.image (fun d => s(d, T.twin d))).card : ℤ) +
    ((DiskD.image (fun d => ({d, T.nextF d, T.prevF d} : Finset (GluedDart C P)))).card : ℤ) = 1 := by
  dsimp only
  set T := gluedDartTri P
  set DiskD := bigTriGluedDarts P M
  set R := 3 * M
  have hM1 : 1 ≤ M := by omega
  have hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD := fun d hd => by
    rw [mem_bigTriGluedDarts_iff] at hd ⊢
    cases d with
    | phys _ => trivial
    | ext fr hfr => exact (inBigTriFace_stepNextF M fr).trans hd
  have hD_card : DiskD.card = 3 * (R ^ 2 - 2) := bigTriGluedDarts_card P hM
  -- 1. `|V_D| = Tnum R - 1`:
  have hV_card : (DiskD.image T.vert).card = Tnum R - 1 := by
    let Vext : Finset (GluedVert C) :=
      ((bigTriVerts M).filter (fun p => inRefVert C.isRhom C.k p = false)).attach.image
        (fun x => GluedVert.ext x.1 ((Finset.mem_filter (s := bigTriVerts M)).mp x.2).2)
    have hV_eq : DiskD.image T.vert = gluedPhysV C ∪ Vext := by
      ext v; simp only [Finset.mem_image, Finset.mem_union, mem_gluedPhysV_iff]
      constructor
      · rintro ⟨d, hd, rfl⟩
        cases d with
        | phys dp => exact Or.inl ⟨dp.u, dp.u_mem, rfl⟩
        | ext fr hfr =>
          rcases inRefFace_false_vert_fin C hfr with hf | ⟨i, hi⟩
          · right
            have hbig := (mem_bigTriGluedDarts_iff P M (.ext fr hfr)).mp hd
            unfold inBigTriFace at hbig; simp only [Bool.and_eq_true] at hbig
            change eisToVert C fr.1 ∈ Vext
            rw [eisToVert_ext C hf]
            refine Finset.mem_image.mpr ⟨⟨fr.1, Finset.mem_filter.mpr ⟨(mem_bigTriVerts M fr.1).mpr hbig.1.1, hf⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · left; change ∃ p hp, eisToVert C fr.1 = .phys p hp
            rw [hi, eisToVert_bdry C i]; exact ⟨_, _, rfl⟩
      · rintro (⟨p, hp, rfl⟩ | hv)
        · obtain ⟨f, hf⟩ := vertex_has_face P hp
          have hcard : (f.erase p).card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hf).2, P.K.faces_card f (Finset.mem_filter.mp hf).1]
          obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp hcard
          have hfeq : f = {p, a, b} := by rw [← Finset.insert_erase (Finset.mem_filter.mp hf).2, her]
          have hpa : p ≠ a := fun h => by subst h; have := Finset.notMem_erase p f; rw [her] at this; simp at this
          have hpb : p ≠ b := fun h => by subst h; have := Finset.notMem_erase p f; rw [her] at this; simp at this
          have hcr := P.K.faces_nondeg p a b (hfeq ▸ (Finset.mem_filter.mp hf).1) hpa hpb hab
          rcases lt_or_gt_of_ne hcr with hneg | hpos
          · refine ⟨.phys ⟨p, b, a, by convert (Finset.mem_filter.mp hf).1 using 1; rw [hfeq]; ext x; simp; tauto,
              by unfold cross2 at hneg ⊢; linarith⟩, (mem_bigTriGluedDarts_iff P M _).mpr trivial, rfl⟩
          · refine ⟨.phys ⟨p, a, b, hfeq ▸ (Finset.mem_filter.mp hf).1, hpos⟩,
              (mem_bigTriGluedDarts_iff P M _).mpr trivial, rfl⟩
        · rcases Finset.mem_image.mp hv with ⟨⟨p, hp_filt⟩, _, rfl⟩
          have hp_big : inBigTri M p = true := (mem_bigTriVerts M p).mp (Finset.mem_filter.mp hp_filt).1
          have hp_nr : inRefVert C.isRhom C.k p = false := (Finset.mem_filter.mp hp_filt).2
          -- Every vertex `p ∈ BigTri(M)` (`M ≥ 1`) belongs to at least one triangle of `BigTri(M)`!
          have hex_dir : ∃ dir : Fin 6, inBigTriFace M (p, dir) = true := by
            unfold inBigTri at hp_big; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_big
            by_cases h1 : p.1 + p.2 < (M : ℤ)
            · refine ⟨0, ?_⟩; unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
              simp [eAdd, unitVec, rotEis]; omega
            · by_cases h2 : -(M : ℤ) < p.1
              · refine ⟨2, ?_⟩; unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
                simp [eAdd, unitVec, rotEis]; omega
              · refine ⟨4, ?_⟩; unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]; unfold inBigTri
                simp [eAdd, unitVec, rotEis]; omega
          obtain ⟨dir, hdir⟩ := hex_dir
          have hnf : inRefFace C.isRhom C.k (p, dir) = false := by unfold inRefFace; rw [hp_nr]; rfl
          exact ⟨.ext (p, dir) hnf, (mem_bigTriGluedDarts_iff P M _).mpr hdir, eisToVert_ext C hp_nr⟩
    have hdisj : Disjoint (gluedPhysV C) Vext := by
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨_, _, rfl⟩ := (mem_gluedPhysV_iff C v).mp h1
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    have hsubV : refVertsFinset C.isRhom C.k ⊆ bigTriVerts M := fun p hp => by
      rw [mem_refVertsFinset] at hp; rw [mem_bigTriVerts]
      have hmg := inRefVert_imp_bigTri_margin C.isRhom hM hp
      unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hphys_card : (gluedPhysV C).card = C.V.card := by
      unfold gluedPhysV
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (GluedVert.phys.inj h)), Finset.card_attach]
    have hext_card : Vext.card = Tnum R - (refVertsFinset C.isRhom C.k).card := by
      unfold Vext
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (GluedVert.ext.inj h)), Finset.card_attach]
      have hfilt : (bigTriVerts M).filter (fun p => inRefVert C.isRhom C.k p = false) =
          bigTriVerts M \ refVertsFinset C.isRhom C.k := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_refVertsFinset, Bool.not_eq_true]
      rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsubV, bigTriVerts_card]
    rw [hV_eq, Finset.card_union_of_disjoint hdisj, hphys_card, hext_card, C.hV_card, refVertsFinset_card]
    have hle : (if C.isRhom then (C.k + 1) ^ 2 else Tnum C.k) ≤ Tnum R := by
      rw [← refVertsFinset_card C.isRhom C.k, ← bigTriVerts_card M]; exact Finset.card_le_card hsubV
    cases hR : C.isRhom <;> simp only [hR, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    · have := one_le_Tnum C.k; omega
    · have : 1 ≤ (C.k + 1) ^ 2 := by nlinarith
      omega
  -- 2. `|F_D| = R^2 - 2`:
  have hF_card : (DiskD.image (fun d => ({d, T.nextF d, T.prevF d} : Finset (GluedDart C P)))).card = R ^ 2 - 2 := by
    set FD := DiskD.image (fun d => ({d, T.nextF d, T.prevF d} : Finset (GluedDart C P)))
    have h3F : 3 * FD.card = DiskD.card := by
      have hfib : ∀ f ∈ FD, (DiskD.filter (fun d => ({d, T.nextF d, T.prevF d} : Finset (GluedDart C P)) = f)).card = 3 := by
        intro f hf; rcases Finset.mem_image.mp hf with ⟨d, hd, rfl⟩
        have hset : DiskD.filter (fun x => ({x, T.nextF x, T.prevF x} : Finset (GluedDart C P)) = {d, T.nextF d, T.prevF d}) =
            {d, T.nextF d, T.prevF d} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ⟨_, heq⟩
            have hx : x ∈ ({d, T.nextF d, T.prevF d} : Finset (GluedDart C P)) := by rw [← heq]; simp
            simpa using hx
          · rintro (rfl | rfl | rfl)
            · exact ⟨hd, rfl⟩
            · refine ⟨hD_nf d hd, ?_⟩
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; rw [T.prevF_nextF]; unfold DartTri.prevF; tauto
            · refine ⟨hD_nf _ (hD_nf d hd), ?_⟩
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; rw [T.nextF_prevF]
              have hpp : T.prevF (T.prevF d) = T.nextF d := by unfold DartTri.prevF; rw [T.nextF_cube]
              rw [hpp]; tauto
        rw [hset]
        have h12 : d ≠ T.nextF d := (T.nextF_ne d).symm
        have h13 : d ≠ T.prevF d := fun h => T.nextF_ne d (by have := congrArg T.nextF h; rwa [T.nextF_prevF] at this)
        have h23 : T.nextF d ≠ T.prevF d := (T.nextF_ne (T.nextF d)).symm
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hpart : ∑ f ∈ FD, (DiskD.filter (fun d => ({d, T.nextF d, T.prevF d} : Finset (GluedDart C P)) = f)).card = DiskD.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext d; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hd => ⟨_, Finset.mem_image_of_mem _ hd, hd, rfl⟩⟩
        · intro f1 _ f2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- 3. `2 * |E_D| = DiskD.card + 3 * R`:
  have hB_card : (DiskD.filter (fun d => T.twin d ∉ DiskD)).card = 3 * R := by
    have hbij : (DiskD.filter (fun d => T.twin d ∉ DiskD)).card =
        ((bigTriDarts M).filter (fun fr => stepTwin fr ∉ bigTriDarts M)).card := by
      refine Finset.card_bij (fun d hd => match d with | .ext fr _ => fr | .phys _ => ((0, 0), 0)) ?_ ?_ ?_
      · intro d hd
        obtain ⟨fr, hfr, rfl, h1, h2⟩ := (bigTriGlued_bdry_iff P hM d).mp (Finset.mem_filter.mp hd)
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      · intro d1 h1 d2 h2 heq
        obtain ⟨fr1, hfr1, rfl, _, _⟩ := (bigTriGlued_bdry_iff P hM d1).mp (Finset.mem_filter.mp h1)
        obtain ⟨fr2, hfr2, rfl, _, _⟩ := (bigTriGlued_bdry_iff P hM d2).mp (Finset.mem_filter.mp h2)
        dsimp only at heq; subst heq; rfl
      · intro fr hfr
        rcases Finset.mem_filter.mp hfr with ⟨h1, h2⟩
        have hnf : inRefFace C.isRhom C.k fr = false := by
          cases h : inRefFace C.isRhom C.k fr
          · rfl
          · exfalso; apply h2
            -- `fr ∈ refDarts` implies `stepTwin fr` lies within distance 1 of `Ω_ref`, hence in `bigTriDarts M`!
            unfold inRefFace at h; simp only [Bool.and_eq_true] at h
            have hmg := inRefVert_imp_bigTri_margin C.isRhom hM h.1.1
            rw [mem_bigTriDarts]; unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]
            have htw1 : (stepTwin fr).1 = eAdd fr.1 (unitVec fr.2) := rfl
            have htw2 : eAdd (stepTwin fr).1 (unitVec (stepTwin fr).2) = fr.1 := by
              unfold stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
            have htw3 : eAdd (stepTwin fr).1 (unitVec ((stepTwin fr).2 + 1)) = eAdd fr.1 (unitVec (fr.2 + 5)) := by
              have := stepTwin_nextF_two fr; rwa [stepNextF_two] at this
            rw [htw2, htw3, htw1]
            have hok : ∀ dir : Fin 6, inBigTri M (eAdd fr.1 (unitVec dir)) = true := fun dir => by
              unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]
              fin_cases dir <;> simp [eAdd, unitVec, rotEis] <;> omega
            simp only [Bool.and_eq_true, hok, true_and, and_true]
            unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        exact ⟨.ext fr hnf, Finset.mem_filter.mpr ((bigTriGlued_bdry_iff P hM _).mpr ⟨fr, hnf, rfl, h1, h2⟩), rfl⟩
    rw [hbij]; exact (bigTriBdry_shoelace_and_vec hM1).1
  have hE_2 : 2 * (DiskD.image (fun d => s(d, T.twin d))).card = DiskD.card + 3 * R := by
    set ED := DiskD.image (fun d => s(d, T.twin d))
    set B := DiskD.filter (fun d => T.twin d ∉ DiskD)
    set C_all := DiskD.filter (fun d => T.twin d ∈ DiskD)
    have hED_B : (B.image (fun d => s(d, T.twin d))).card = B.card := by
      refine Finset.card_image_of_injOn fun d1 h1 d2 h2 heq => ?_
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd (h ▸ (Finset.mem_filter.mp h1).1) (Finset.mem_filter.mp h2).2
    have hED_C : 2 * (C_all.image (fun d => s(d, T.twin d))).card = C_all.card := by
      set EC := C_all.image (fun d => s(d, T.twin d))
      have hfib : ∀ e ∈ EC, (C_all.filter (fun d => s(d, T.twin d) = e)).card = 2 := by
        intro e he; rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
        have hset : C_all.filter (fun x => s(x, T.twin x) = s(d, T.twin d)) = {d, T.twin d} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; left; rfl; right; rfl
          · rintro (rfl | rfl)
            · exact ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).2, by rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).1⟩,
                Or.inr ⟨rfl, T.twin_invol d⟩⟩
        rw [hset, Finset.card_pair (T.twin_ne d).symm]
      have hpart : ∑ e ∈ EC, (C_all.filter (fun d => s(d, T.twin d) = e)).card = C_all.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext d; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hd => ⟨_, Finset.mem_image_of_mem _ hd, hd, rfl⟩⟩
        · intro e1 _ e2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hED_union : ED = B.image (fun d => s(d, T.twin d)) ∪ C_all.image (fun d => s(d, T.twin d)) := by
      ext e; simp only [ED, B, C_all, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨d, hd, rfl⟩; by_cases htw : T.twin d ∈ DiskD
        · exact Or.inr ⟨d, ⟨hd, htw⟩, rfl⟩
        · exact Or.inl ⟨d, ⟨hd, htw⟩, rfl⟩
      · rintro (⟨d, ⟨hd, _⟩, rfl⟩ | ⟨d, ⟨hd, _⟩, rfl⟩) <;> exact ⟨d, hd, rfl⟩
    have hED_disj : Disjoint (B.image (fun d => s(d, T.twin d))) (C_all.image (fun d => s(d, T.twin d))) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨d1, hd1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨d2, hd2, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).2
      · exact (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).1
    have hBC : B.card + C_all.card = DiskD.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := DiskD) (p := fun d => T.twin d ∈ DiskD)
      change C_all.card + B.card = DiskD.card at h1
      omega
    rw [hED_union, Finset.card_union_of_disjoint hED_disj]; omega
  -- Combine `2 * (|V_D| - |E_D| + |F_D|) = 2`:
  have hT2 : 2 * Tnum R = (R + 1) * (R + 2) := two_mul_Tnum R
  have hT1 : 1 ≤ Tnum R := one_le_Tnum R
  have hR2 : 2 ≤ R ^ 2 := by dsimp only [R]; nlinarith
  have h2_eq : 2 * (((DiskD.image T.vert).card : ℤ) -
      ((DiskD.image (fun d => s(d, T.twin d))).card : ℤ) +
      ((DiskD.image (fun d => ({d, T.nextF d, T.prevF d} : Finset (GluedDart C P)))).card : ℤ)) = 2 := by
    rw [hV_card, hF_card]
    have hEr : (2 : ℤ) * ((DiskD.image (fun d => s(d, T.twin d))).card : ℤ) = (DiskD.card : ℤ) + 3 * (R : ℤ) := by
      exact_mod_cast hE_2
    have hDr : (DiskD.card : ℤ) = 3 * (((R ^ 2 - 2 : ℕ) : ℤ)) := by exact_mod_cast hD_card
    have hTr : (2 : ℤ) * (Tnum R : ℤ) = ((R : ℤ) + 1) * ((R : ℤ) + 2) := by exact_mod_cast hT2
    rw [Nat.cast_sub hR2] at hDr ⊢
    rw [Nat.cast_sub hT1]
    push_cast at hDr ⊢; linarith
  omega

/-! ### Part 2: Flat collar walks, dual connectivity, vertex connectivity & `HomotopyDiskPlane` -/

/-- Exact perimeter boundary dart of `BigTri(M)` at index `i < 3 * (3 * M)`. -/
def bigTriBdryFrame (M i : ℕ) : DevFrame :=
  let p := bdryEis false (3 * M) i
  ((p.1 - (M : ℤ), p.2 - (M : ℤ)), bdryDir false (3 * M) i)

/-- Every boundary dart of `BigTri(M)` (`M ≥ C.k + 2`) has `inRefFace = false`. -/
lemma bigTriBdryFrame_not_ref (C : ContainerData) {M : ℕ} (hM : C.k + 2 ≤ M) {i : ℕ} (hi : i < 3 * (3 * M)) :
    inRefFace C.isRhom C.k (bigTriBdryFrame M i) = false := by
  have hM1 : 1 ≤ M := by omega
  have hbd := (bigTriBdry_iff hM1 (bigTriBdryFrame M i)).mpr ⟨⟨i, hi⟩, rfl⟩
  cases h : inRefFace C.isRhom C.k (bigTriBdryFrame M i)
  · rfl
  · exfalso; apply hbd.2
    unfold inRefFace at h; simp only [Bool.and_eq_true] at h
    have hmg := inRefVert_imp_bigTri_margin C.isRhom hM h.1.1
    rw [mem_bigTriDarts]; unfold inBigTriFace; rw [stepNextF_one, stepNextF_two]
    set fr := bigTriBdryFrame M i
    have htw1 : (stepTwin fr).1 = eAdd fr.1 (unitVec fr.2) := rfl
    have htw2 : eAdd (stepTwin fr).1 (unitVec (stepTwin fr).2) = fr.1 := by
      unfold stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
    have htw3 : eAdd (stepTwin fr).1 (unitVec ((stepTwin fr).2 + 1)) = eAdd fr.1 (unitVec (fr.2 + 5)) := by
      have := stepTwin_nextF_two fr; rwa [stepNextF_two] at this
    rw [htw2, htw3, htw1]
    have hok : ∀ dir : Fin 6, inBigTri M (eAdd fr.1 (unitVec dir)) = true := fun dir => by
      unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]
      fin_cases dir <;> simp [eAdd, unitVec, rotEis] <;> omega
    simp only [Bool.and_eq_true, hok, true_and, and_true]
    unfold inBigTri; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- Advancing one step along the boundary of `BigTri(M)` (`i → i + 1 mod 9M`) via a flat collar
walk staying inside `Collar` and `C_col`! -/
lemma bigTri_collar_step {C : ContainerData} (P : PhysicalComplex C) {M : ℕ} (hM : C.k + 2 ≤ M)
    (i : Fin (3 * (3 * M))) :
    let T := gluedDartTri P
    let DiskD := bigTriGluedDarts P M
    let B := DiskD.filter (fun x => T.twin x ∉ DiskD)
    let C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
    let V_bd := B.image T.vert
    let Collar := DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd)
    let C_col := C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)
    let R := 3 * M
    let iNext : Fin (3 * R) := ⟨(i.val + 1) % (3 * R), Nat.mod_lt _ (by omega)⟩
    let d1 : GluedDart C P := .ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM i.isLt)
    let d2 : GluedDart C P := .ext (bigTriBdryFrame M iNext.val) (bigTriBdryFrame_not_ref C hM iNext.isLt)
    ∃ w : List DartStep,
      DualWalkValid T Collar C_col d1 w ∧ walkDart T d1 w = d2 ∧
      walkDevFrame (bigTriBdryFrame M i.val) w = bigTriBdryFrame M iNext.val := by
  dsimp only
  set T := gluedDartTri P
  set DiskD := bigTriGluedDarts P M
  set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set V_bd := B.image T.vert
  set Collar := DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd)
  set C_col := C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)
  let R := 3 * M
  have hM1 : 1 ≤ M := by omega
  have hR1 : 1 ≤ R := by dsimp only [R]; omega
  let iNext : Fin (3 * (3 * M)) := ⟨(i.val + 1) % (3 * (3 * M)), Nat.mod_lt _ (by omega)⟩
  let fr1 := bigTriBdryFrame M i.val
  let fr2 := bigTriBdryFrame M iNext.val
  have hfr1_bd := (bigTriBdry_iff hM1 fr1).mpr ⟨i, rfl⟩
  have hfr2_bd := (bigTriBdry_iff hM1 fr2).mpr ⟨iNext, rfl⟩
  have hd1_B : GluedDart.ext fr1 (bigTriBdryFrame_not_ref C hM i.isLt) ∈ B :=
    Finset.mem_filter.mpr ((bigTriGlued_bdry_iff P hM _).mpr ⟨fr1, _, rfl, hfr1_bd.1, hfr1_bd.2⟩)
  have hd2_B : GluedDart.ext fr2 (bigTriBdryFrame_not_ref C hM iNext.isLt) ∈ B :=
    Finset.mem_filter.mpr ((bigTriGlued_bdry_iff P hM _).mpr ⟨fr2, _, rfl, hfr2_bd.1, hfr2_bd.2⟩)
  have hhead_eq : (stepNextF fr1).1 = fr2.1 := by
    dsimp only [fr1, fr2, iNext, bigTriBdryFrame, stepNextF]
    have hs := bdryEis_step false hR1 (by unfold refBdryLen; simp only [Bool.false_eq_true, ↓reduceIte]; exact i.isLt)
    have hL : refBdryLen false R = 3 * R := by unfold refBdryLen; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hL] at hs
    ext <;> (have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs;
             dsimp only [eAdd, R] at h1 h2 ⊢; omega)
  -- Every vertex on `∂BigTri(M)` is strictly outside `Ω_ref` (distance ≥ 2 from `Ω_ref`), so every dart touching `V_bd` is `.ext` and `inRefFace = false`!
  have hfr2_v_bd : T.vert (GluedDart.ext fr2 (bigTriBdryFrame_not_ref C hM iNext.isLt)) ∈ V_bd :=
    Finset.mem_image_of_mem T.vert hd2_B
  have hnot_ref_near : ∀ fr : DevFrame, inBigTriFace M fr = true →
      (fr.1 = fr2.1 ∨ (stepNextF fr).1 = fr2.1 ∨ (stepNextF (stepNextF fr)).1 = fr2.1) →
      inRefFace C.isRhom C.k fr = false := by
    intro fr _ htouch
    have hv_out : -(M : ℤ) = fr2.1.1 ∨ -(M : ℤ) = fr2.1.2 ∨ fr2.1.1 + fr2.1.2 = (M : ℤ) := by
      dsimp only [fr2, bigTriBdryFrame, bdryEis]
      have hr : iNext.val / R < 3 := Nat.div_lt_of_lt_mul (by have := iNext.isLt; dsimp only [R]; omega)
      match hre : iNext.val / R with
      | 0 | 1 | 2 => simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [R] at hre ⊢; omega
      | _ + 3 => exact absurd hr (by omega)
    cases h : inRefFace C.isRhom C.k fr
    · rfl
    · exfalso
      unfold inRefFace at h; simp only [Bool.and_eq_true] at h
      have h1 := inRefVert_imp_bigTri_margin C.isRhom hM h.1.1
      have h2 := inRefVert_imp_bigTri_margin C.isRhom hM h.1.2
      have h3 := inRefVert_imp_bigTri_margin C.isRhom hM h.2
      rcases htouch with ht | ht | ht
      · have hx := congrArg Prod.fst ht; have hy := congrArg Prod.snd ht; omega
      · have hx := congrArg Prod.fst ht; have hy := congrArg Prod.snd ht; omega
      · have hx := congrArg Prod.fst ht; have hy := congrArg Prod.snd ht; omega
  -- Check whether `iNext` is a corner of `BigTri(M)` (`iNext.val % R = 0`) or a flat side vertex (`iNext.val % R ≠ 0`):
  by_cases hcor : iNext.val % R = 0
  · -- Corner turn! `fr2 = stepNextF fr1`! So `w = [.nextF]` works in 1 step!
    have hdir2 : fr2 = stepNextF fr1 := by
      apply Prod.ext hhead_eq.symm
      dsimp only [fr1, fr2, bigTriBdryFrame, stepNextF]
      have hr1 : i.val / R < 3 := Nat.div_lt_of_lt_mul (by have := i.isLt; dsimp only [R]; omega)
      have hlast : i.val % R = R - 1 := by
        dsimp only [iNext] at hcor
        by_cases hwrap : i.val + 1 < 3 * R
        · rw [Nat.mod_eq_of_lt hwrap] at hcor
          have hlt := Nat.mod_lt i.val (by omega : 0 < R)
          have h1 : (i.val % R + 1) % R = 0 := by
            have hadd := Nat.add_mod i.val 1 R
            rw [hcor] at hadd
            by_cases hR2 : 1 < R
            · rw [Nat.mod_eq_of_lt hR2] at hadd; exact hadd.symm
            · have hReq1 : R = 1 := by omega
              rw [hReq1, Nat.mod_one]
          have h2 : i.val % R + 1 = R := by
            by_cases hlt' : i.val % R + 1 < R
            · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
            · omega
          omega
        · have hi_eq : i.val = 3 * R - 1 := by have := i.isLt; dsimp only [R]; omega
          have heq : 3 * R - 1 = 2 * R + (R - 1) := by omega
          rw [hi_eq, heq]; exact mul_add_mod_right 2 (R - 1) R (by omega)
      have hdm : (i.val / R) * R + i.val % R = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val R
      match hre : i.val / R with
      | 0 =>
        rw [hre] at hdm
        have hi_eq : i.val + 1 = R := by omega
        have hn : iNext.val = R := by dsimp only [iNext]; rw [hi_eq]; exact Nat.mod_eq_of_lt (by omega)
        change bdryDir false R iNext.val = bdryDir false R i.val + 2
        unfold bdryDir; rw [hn, hre, Nat.div_self hR1]; decide
      | 1 =>
        rw [hre] at hdm
        have hi_eq : i.val + 1 = 2 * R := by omega
        have hn : iNext.val = 2 * R := by dsimp only [iNext]; rw [hi_eq]; exact Nat.mod_eq_of_lt (by omega)
        change bdryDir false R iNext.val = bdryDir false R i.val + 2
        unfold bdryDir; rw [hn, hre, show 2 * R = 2 * R + 0 by omega, mul_add_div_right 2 0 R hR1 hR1]; decide
      | 2 =>
        rw [hre] at hdm
        have hi_eq : i.val + 1 = 3 * R := by omega
        have hn : iNext.val = 0 := by dsimp only [iNext]; rw [hi_eq, Nat.mod_self]
        change bdryDir false R iNext.val = bdryDir false R i.val + 2
        unfold bdryDir; rw [hn, hre, Nat.zero_div]; decide
      | _ + 3 => exact absurd hr1 (by omega)
    refine ⟨[.nextF], ?_, ?_, ?_⟩
    · refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd1_B).1, Or.inl (Finset.mem_image_of_mem T.vert hd1_B)⟩, ?_⟩
      change GluedDart.ext (stepNextF fr1) _ ∈ Collar
      have hdeq : (GluedDart.ext (stepNextF fr1) (by rw [inRefFace_stepNextF]; exact bigTriBdryFrame_not_ref C hM i.isLt) : GluedDart C P) =
          .ext fr2 (bigTriBdryFrame_not_ref C hM iNext.isLt) := by simp only [hdir2]
      rw [hdeq]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd2_B).1, Or.inl hfr2_v_bd⟩
    · simp only [walkDart, stepDart]; change GluedDart.ext (stepNextF fr1) _ = _; simp only [← hdir2]; rfl
    · simp only [walkDevFrame]; exact hdir2.symm
  · -- Flat side vertex! `fr2.2 = fr1.2` and `fr2.1 = (stepNextF fr1).1`!
    -- Walk `w = [.nextF, .twin, .nextF, .twin, .nextF]` pivots around the flat vertex `fr2.1` through 3 triangles all incident to `fr2.1 ∈ V_bd`!
    have hdir2 : fr2.2 = fr1.2 := by
      change bdryDir false R iNext.val = bdryDir false R i.val
      unfold bdryDir
      have hdm : (i.val / R) * R + i.val % R = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val R
      have hlt : i.val % R + 1 < R := by
        have hm := Nat.mod_lt i.val hR1
        by_contra hge
        have hlast : i.val % R = R - 1 := by omega
        apply hcor; dsimp only [iNext]
        by_cases hw : i.val + 1 < 3 * R
        · rw [Nat.mod_eq_of_lt hw, show i.val + 1 = (i.val / R + 1) * R by nlinarith, Nat.mul_mod_left]
        · have : i.val + 1 = 3 * R := by have := i.isLt; dsimp only [R]; omega
          rw [this, Nat.mod_self, Nat.zero_mod]
      have hw : i.val + 1 < 3 * R := by have := i.isLt; have hr : i.val / R < 3 := Nat.div_lt_of_lt_mul (by dsimp only [R]; omega); nlinarith
      have hdiv : iNext.val / R = i.val / R := by
        dsimp only [iNext]; rw [Nat.mod_eq_of_lt hw, show i.val + 1 = (i.val / R) * R + (i.val % R + 1) by omega]
        exact mul_add_div_right (i.val / R) (i.val % R + 1) R hR1 hlt
      rw [hdiv]
    -- Trace the 5 intermediate frames `a0 = fr1, a1 = nextF a0, a2 = twin a1, a3 = nextF a2, a4 = twin a3, a5 = nextF a4 = fr2`:
    set a1 := stepNextF fr1
    set a2 := stepTwin a1
    set a3 := stepNextF a2
    set a4 := stepTwin a3
    set a5 := stepNextF a4
    have ha5 : a5 = fr2 := by
      apply Prod.ext
      · change eAdd (eAdd (eAdd (eAdd (stepNextF fr1).1 (unitVec (fr1.2 + 2))) (unitVec (fr1.2 + 2 + 3)))
            (unitVec (fr1.2 + 2 + 3 + 2))) (unitVec (fr1.2 + 2 + 3 + 2 + 3)) = fr2.1
        rw [hhead_eq, eAdd_assoc, eAdd_assoc, eAdd_assoc]
        have h0 : eAdd (unitVec (fr1.2 + 2))
            (eAdd (unitVec (fr1.2 + 2 + 3))
              (eAdd (unitVec (fr1.2 + 2 + 3 + 2)) (unitVec (fr1.2 + 2 + 3 + 2 + 3)))) = (0, 0) := by
          generalize fr1.2 = dd; fin_cases dd <;> decide
        rw [h0, eAdd_zero]
      · rw [hdir2]; unfold a5 a4 a3 a2 a1 stepNextF stepTwin; dsimp only; generalize fr1.2 = dd; fin_cases dd <;> decide
    have ha2_big : inBigTriFace M a2 = true := by
      have hb1 := (mem_bigTriDarts M fr1).mp hfr1_bd.1
      have hb2 := (mem_bigTriDarts M fr2).mp hfr2_bd.1
      unfold inBigTriFace at hb1 hb2 ⊢
      rw [stepNextF_one, stepNextF_two] at hb1 hb2 ⊢
      simp only [Bool.and_eq_true] at hb1 hb2 ⊢
      unfold a2 a1 stepTwin stepNextF; dsimp only
      have hp2 : eAdd fr1.1 (unitVec fr1.2) = fr2.1 := hhead_eq
      rw [← hdir2] at hb1 hp2 ⊢
      have hp2x := congrArg Prod.fst hp2
      have hp2y := congrArg Prod.snd hp2
      unfold inBigTri at hb1 hb2 ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2 ⊢
      generalize fr2.2 = dd at hb1 hb2 hp2x hp2y ⊢
      fin_cases dd <;> simp [eAdd, unitVec, rotEis] at hb1 hb2 hp2x hp2y ⊢ <;> omega
    have ha4_big : inBigTriFace M a4 = true := by
      have : a4 = stepNextF (stepNextF fr2) := by
        rw [← ha5]; exact (stepNextF_cube a4).symm
      rw [this, inBigTriFace_stepNextF, inBigTriFace_stepNextF]
      exact (mem_bigTriDarts M fr2).mp hfr2_bd.1
    have ha1_big : inBigTriFace M a1 = true := by rw [inBigTriFace_stepNextF]; exact (mem_bigTriDarts M fr1).mp hfr1_bd.1
    have ha3_big : inBigTriFace M a3 = true := by rw [inBigTriFace_stepNextF]; exact ha2_big
    have ha1_nf : inRefFace C.isRhom C.k a1 = false := by rw [inRefFace_stepNextF]; exact bigTriBdryFrame_not_ref C hM i.isLt
    have ha2_nf : inRefFace C.isRhom C.k a2 = false := hnot_ref_near a2 ha2_big (Or.inr (Or.inl (by
      unfold a2 a1 stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]; exact hhead_eq)))
    have ha3_nf : inRefFace C.isRhom C.k a3 = false := by rw [inRefFace_stepNextF]; exact ha2_nf
    have ha4_nf : inRefFace C.isRhom C.k a4 = false := hnot_ref_near a4 ha4_big (Or.inr (Or.inl (by
      have := congrArg Prod.fst ha5; exact this)))
    have htw1 : T.twin (.ext a1 ha1_nf) = .ext a2 ha2_nf := gluedTwin_ext_int P ha1_nf ha2_nf
    have htw3 : T.twin (.ext a3 ha3_nf) = .ext a4 ha4_nf := gluedTwin_ext_int P ha3_nf ha4_nf
    have hcol_of_v : ∀ (fr : DevFrame) (hfr : inRefFace C.isRhom C.k fr = false),
        inBigTriFace M fr = true →
        (fr.1 = fr2.1 ∨ (stepNextF fr).1 = fr2.1 ∨ (stepNextF (stepNextF fr)).1 = fr2.1) →
        GluedDart.ext fr hfr ∈ Collar := fun fr hfr hbig ht => by
      refine Finset.mem_filter.mpr ⟨(mem_bigTriGluedDarts_iff P M _).mpr hbig, ?_⟩
      rcases ht with h | h | h
      · left; change eisToVert C fr.1 ∈ V_bd; rw [h]; exact hfr2_v_bd
      · right; left; unfold DartTri.head; rw [← T.vert_nextF]; change eisToVert C (stepNextF fr).1 ∈ V_bd; rw [h]; exact hfr2_v_bd
      · right; right; change eisToVert C (stepNextF (stepNextF fr)).1 ∈ V_bd; rw [h]; exact hfr2_v_bd
    have hccol_of_v : ∀ (fr : DevFrame) (hfr : inRefFace C.isRhom C.k fr = false),
        inBigTriFace M fr = true → inBigTriFace M (stepTwin fr) = true →
        inRefFace C.isRhom C.k (stepTwin fr) = false →
        (fr.1 = fr2.1 ∨ (stepNextF fr).1 = fr2.1) →
        GluedDart.ext fr hfr ∈ C_col := fun fr hfr hbig1 hbig2 hnf2 ht => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_bigTriGluedDarts_iff P M _).mpr hbig1, ?_⟩, ?_⟩
      · change gluedTwin P (.ext fr hfr) ∈ DiskD; rw [gluedTwin_ext_int P hfr hnf2, mem_bigTriGluedDarts_iff]; exact hbig2
      · rcases ht with h | h
        · left; change eisToVert C fr.1 ∈ V_bd; rw [h]; exact hfr2_v_bd
        · right; unfold DartTri.head; rw [← T.vert_nextF]; change eisToVert C (stepNextF fr).1 ∈ V_bd; rw [h]; exact hfr2_v_bd
    refine ⟨[.nextF, .twin, .nextF, .twin, .nextF], ?_, ?_, ?_⟩
    · refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd1_B).1, Or.inl (Finset.mem_image_of_mem T.vert hd1_B)⟩, ?_⟩
      change GluedDart.ext a1 ha1_nf ∈ C_col ∧ _
      refine ⟨hccol_of_v a1 ha1_nf ha1_big ha2_big ha2_nf (Or.inl hhead_eq), ?_⟩
      change DualWalkValid T Collar C_col (T.twin (.ext a1 ha1_nf)) _
      rw [htw1]
      refine ⟨hcol_of_v a2 ha2_nf ha2_big (Or.inr (Or.inl (by
        unfold a2 a1 stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]; exact hhead_eq))), ?_⟩
      change GluedDart.ext a3 ha3_nf ∈ C_col ∧ _
      refine ⟨hccol_of_v a3 ha3_nf ha3_big ha4_big ha4_nf (Or.inl (by
        unfold a3 a2 a1 stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]; exact hhead_eq)), ?_⟩
      change DualWalkValid T Collar C_col (T.twin (.ext a3 ha3_nf)) _
      rw [htw3]
      refine ⟨hcol_of_v a4 ha4_nf ha4_big (Or.inr (Or.inl (congrArg Prod.fst ha5))), ?_⟩
      change GluedDart.ext a5 _ ∈ Collar
      have hdeq : (GluedDart.ext a5 (by rw [inRefFace_stepNextF]; exact ha4_nf) : GluedDart C P) =
          .ext fr2 (bigTriBdryFrame_not_ref C hM iNext.isLt) := by simp only [ha5]
      rw [hdeq]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd2_B).1, Or.inl hfr2_v_bd⟩
    · simp only [walkDart, stepDart]
      change T.nextF (T.twin (T.nextF (T.twin (.ext a1 ha1_nf)))) = _
      rw [htw1]; change T.nextF (T.twin (.ext a3 ha3_nf)) = _; rw [htw3]
      change GluedDart.ext a5 _ = _; simp only [ha5]; rfl
    · simp only [walkDevFrame]; exact ha5

/-- Reachability of every boundary dart of `BigTri(M)` from `d_bd = bigTriBdryFrame M 0`
along a flat collar walk! -/
lemma bigTri_collar_reach {C : ContainerData} (P : PhysicalComplex C) {M : ℕ} (hM : C.k + 2 ≤ M)
    (i : Fin (3 * (3 * M))) :
    let T := gluedDartTri P
    let DiskD := bigTriGluedDarts P M
    let B := DiskD.filter (fun x => T.twin x ∉ DiskD)
    let C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
    let V_bd := B.image T.vert
    let Collar := DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd)
    let C_col := C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)
    let d0 : GluedDart C P := .ext (bigTriBdryFrame M 0) (bigTriBdryFrame_not_ref C hM (by omega))
    let di : GluedDart C P := .ext (bigTriBdryFrame M i.val) (bigTriBdryFrame_not_ref C hM i.isLt)
    ∃ w : List DartStep,
      DualWalkValid T Collar C_col d0 w ∧ walkDart T d0 w = di ∧
      walkDevFrame (bigTriBdryFrame M 0) w = bigTriBdryFrame M i.val := by
  dsimp only
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    have hM1 : 1 ≤ M := by omega
    have hbd0 := (bigTriBdry_iff hM1 (bigTriBdryFrame M 0)).mpr ⟨⟨0, by omega⟩, rfl⟩
    have hd0_B : GluedDart.ext (bigTriBdryFrame M 0) (bigTriBdryFrame_not_ref C hM (by omega)) ∈
        (bigTriGluedDarts P M).filter (fun x => (gluedDartTri P).twin x ∉ bigTriGluedDarts P M) :=
      Finset.mem_filter.mpr ((bigTriGlued_bdry_iff P hM _).mpr ⟨_, _, rfl, hbd0.1, hbd0.2⟩)
    exact ⟨[], Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd0_B).1, Or.inl (Finset.mem_image_of_mem _ hd0_B)⟩, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨w1, hv1, hw1, hf1⟩ := ih (by omega)
    obtain ⟨w2, hv2, hw2, hf2⟩ := bigTri_collar_step P hM ⟨m, by omega⟩
    have hmod : (m + 1) % (3 * (3 * M)) = m + 1 := Nat.mod_eq_of_lt hn
    refine ⟨w1 ++ w2, dualWalkValid_append hv1 (hw1.symm ▸ hv2), ?_, ?_⟩
    · rw [walkDart_append, hw1, hw2]; simp only [hmod]
    · rw [walkDevFrame_append, hf1, hf2]; simp only [hmod]


end Conjectures.ArxivProblems.TriangularMinusOneAux
