import Conjectures.ArxivProblems.TriangularMinusOne.GluedPlaneEis

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.3 (Part 2: Glued plane triangulation `GluedVert`, `GluedDart`, `DartTri`, `PlaneTri`,
minimum degree `≥ 4`, simplicity `no_loop` / `no_parallel`, `wall_three_sectors`, and the
master weighted angle inequality Lemma 3.1 `(eq:W3)`) of the Erdős–Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Part 1: Physical darts, glued vertices, glued darts, and `DartTri` -/

/-- Oriented CCW dart `(u → v)` on the left physical face `{u, v, w} ∈ P.K.faces`. -/
structure PhysDart (C : ContainerData) (P : PhysicalComplex C) where
  u : Pt
  v : Pt
  w : Pt
  hface : ({u, v, w} : Finset Pt) ∈ P.K.faces
  hccw : 0 < cross2 u v w

namespace PhysDart

variable {C : ContainerData} {P : PhysicalComplex C}

lemma ext {a b : PhysDart C P} (u : a.u = b.u) (v : a.v = b.v) (w : a.w = b.w) :
    a = b := by
  cases a; cases b; congr

lemma ne_uv (d : PhysDart C P) : d.u ≠ d.v := fun h => by
  have := d.hccw; rw [h] at this; unfold cross2 at this; linarith

lemma ne_uw (d : PhysDart C P) : d.u ≠ d.w := fun h => by
  have := d.hccw; rw [h] at this; unfold cross2 at this; linarith

lemma ne_vw (d : PhysDart C P) : d.v ≠ d.w := fun h => by
  have := d.hccw; rw [h] at this; unfold cross2 at this; linarith

lemma u_mem (d : PhysDart C P) : d.u ∈ C.V := P.K.faces_sub _ d.hface (by simp)
lemma v_mem (d : PhysDart C P) : d.v ∈ C.V := P.K.faces_sub _ d.hface (by simp)
lemma w_mem (d : PhysDart C P) : d.w ∈ C.V := P.K.faces_sub _ d.hface (by simp)

lemma edge_mem (d : PhysDart C P) : s(d.u, d.v) ∈ P.K.edges :=
  P.K.faces_edges _ d.hface d.u (by simp) d.v (by simp) d.ne_uv

lemma nextNbr_eq (d : PhysDart C P) : nextNbr P d.u d.v = d.w :=
  nextNbr_eq_of_face P d.hface d.hccw

lemma prevNbr_eq (d : PhysDart C P) : prevNbr P d.u d.w = d.v :=
  prevNbr_eq_of_face P d.hface d.hccw

/-- Advance CCW around the physical triangle `{u, v, w}`: `(u, v, w) ↦ (v, w, u)`. -/
def nextF (d : PhysDart C P) : PhysDart C P where
  u := d.v
  v := d.w
  w := d.u
  hface := by convert d.hface using 1; ext x; simp; tauto
  hccw := by have := d.hccw; unfold cross2 at this ⊢; linarith

lemma nextF_cube (d : PhysDart C P) : d.nextF.nextF.nextF = d := by
  apply PhysDart.ext <;> rfl

lemma nextF_ne (d : PhysDart C P) : d.nextF ≠ d := fun h =>
  d.ne_uv (congrArg PhysDart.u h).symm

end PhysDart

/-- Quotient-free vertex type of the glued plane triangulation `T_hat`:
physical vertices `v ∈ C.V` plus strict exterior Eisenstein lattice points `p ∉ Ω_ref`. -/
inductive GluedVert (C : ContainerData) where
  | phys (v : Pt) (hv : v ∈ C.V)
  | ext (p : Eis) (hp : inRefVert C.isRhom C.k p = false)

/-- Quotient-free dart type of `T_hat`:
physical CCW darts `PhysDart C P` plus exterior Eisenstein lattice darts `inRefFace = false`. -/
inductive GluedDart (C : ContainerData) (P : PhysicalComplex C) where
  | phys (d : PhysDart C P)
  | ext (fr : DevFrame) (hfr : inRefFace C.isRhom C.k fr = false)

/-- Convert an Eisenstein vertex outside `int(Ω_ref)` to its canonical `GluedVert C`. -/
noncomputable def eisToVert (C : ContainerData) (p : Eis) : GluedVert C :=
  if h : inRefVert C.isRhom C.k p = false then
    .ext p h
  else if hb : ∃ i : Fin C.Q.length, p = bdryEis C.isRhom C.k i.val then
    .phys C.Q[hb.choose] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem hb.choose.isLt)))
  else
    .phys (C.Q[0]'(by have := C.hstar.len_ge; omega))
      (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (by have := C.hstar.len_ge; omega))))

lemma eisToVert_ext (C : ContainerData) {p : Eis} (hp : inRefVert C.isRhom C.k p = false) :
    eisToVert C p = .ext p hp := by
  unfold eisToVert; rw [dite_eq_left_of_eq_true (eq_true hp)]

lemma eisToVert_bdry (C : ContainerData) (i : Fin C.Q.length) :
    eisToVert C (bdryEis C.isRhom C.k i.val) =
      .phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))) := by
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  have hi_lt : i.val < refBdryLen C.isRhom C.k := by rw [← qLen_eq_refBdryLen C]; exact i.isLt
  have hin : inRefVert C.isRhom C.k (bdryEis C.isRhom C.k i.val) = true := bdryEis_inRefVert C.isRhom hk1 hi_lt
  have hnf : ¬ inRefVert C.isRhom C.k (bdryEis C.isRhom C.k i.val) = false := by rw [hin]; simp
  have hex : ∃ j : Fin C.Q.length, bdryEis C.isRhom C.k i.val = bdryEis C.isRhom C.k j.val := ⟨i, rfl⟩
  unfold eisToVert
  rw [dite_eq_right_of_eq_false (eq_false hnf), dite_eq_left_of_eq_true (eq_true hex)]
  have hj_lt : hex.choose.val < refBdryLen C.isRhom C.k := by rw [← qLen_eq_refBdryLen C]; exact hex.choose.isLt
  have hij : hex.choose = i := Fin.ext (bdryEis_inj C.isRhom hk1 hj_lt hi_lt hex.choose_spec.symm)
  simp only [hij]

/-- Auxiliary: if `fr` has `inRefFace = false`, its tail is either strict exterior or `bdryEis i`. -/
lemma inRefFace_false_vert_fin (C : ContainerData) {fr : DevFrame}
    (hfr : inRefFace C.isRhom C.k fr = false) :
    inRefVert C.isRhom C.k fr.1 = false ∨ ∃ i : Fin C.Q.length, fr.1 = bdryEis C.isRhom C.k i.val := by
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  rcases inRefFace_false_vert C.isRhom hk1 hfr with h | ⟨i, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨i.val, by rw [qLen_eq_refBdryLen C]; exact i.isLt⟩, hi⟩

/-- Helper: boundary dart uniqueness for `PhysDart`: if `s(d.u, d.v) ∈ polyEdgeSet C.Q`, then
`(d.u, d.v) = (C.Q[i], C.Q[nextFin i])` for a unique `i : Fin C.Q.length`. -/
lemma physDart_bdry_iff {C : ContainerData} {P : PhysicalComplex C} (d : PhysDart C P) :
    s(d.u, d.v) ∈ polyEdgeSet C.Q ↔ ∃ i : Fin C.Q.length, d.u = C.Q[i] ∧ d.v = C.Q[nextFin i] := by
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨i, _, hi⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, h1.symm, h2.symm⟩
    · exfalso
      have hface : ({C.Q[i], C.Q[nextFin i], d.w} : Finset Pt) ∈ P.K.faces := by
        convert d.hface using 1; rw [h1, h2]; ext x; simp; tauto
      have hpos := P.hbdry_face_ccw i d.w hface
      have hccw := d.hccw
      rw [← h1, ← h2] at hccw
      unfold cross2 at hpos hccw; linarith
  · rintro ⟨i, hu, hv⟩
    rw [hu, hv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The canonical boundary physical dart `Q[i] → Q[nextFin i]`. -/
noncomputable def bdryPhysDart {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length) :
    PhysDart C P :=
  let h := (bdry_edge_one_sided P i).1
  ⟨C.Q[i], C.Q[nextFin i], h.choose, h.choose_spec.1, h.choose_spec.2⟩

lemma bdryPhysDart_unique {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    (d : PhysDart C P) (hu : d.u = C.Q[i]) (hv : d.v = C.Q[nextFin i]) :
    d = bdryPhysDart P i := by
  apply PhysDart.ext
  · exact hu
  · exact hv
  · have h1 := d.nextNbr_eq; rw [hu, hv] at h1
    have h2 := (bdryPhysDart P i).nextNbr_eq
    exact h1.symm.trans h2

/-- Glued twin map on `GluedDart C P`. -/
noncomputable def gluedTwin {C : ContainerData} (P : PhysicalComplex C) :
    GluedDart C P → GluedDart C P
  | .phys d =>
    if hb : ∃ i : Fin C.Q.length, d.u = C.Q[i] ∧ d.v = C.Q[nextFin i] then
      have hk1 : 1 ≤ C.k := by have := C.hk; omega
      have hi : hb.choose.val < refBdryLen C.isRhom C.k := by rw [← qLen_eq_refBdryLen C]; exact hb.choose.isLt
      .ext (extBdryDart C.isRhom C.k hb.choose.val)
        ((inRefFace_extBdry_iff C.isRhom hk1 _).mpr ⟨⟨hb.choose.val, hi⟩, rfl⟩).1
    else
      have hnot_bd : s(d.u, d.v) ∉ polyEdgeSet C.Q := fun h => hb ((physDart_bdry_iff d).mp h)
      have hright := (int_edge_left_right_faces P d.edge_mem hnot_bd).2
      .phys ⟨d.v, d.u, hright.choose,
        by convert hright.choose_spec.1 using 1; ext x; simp; tauto,
        by have := hright.choose_spec.2; unfold cross2 at this ⊢; linarith⟩
  | .ext fr hfr =>
    if hb : ∃ i : Fin C.Q.length, fr = extBdryDart C.isRhom C.k i.val then
      .phys (bdryPhysDart P hb.choose)
    else
      have htw : inRefFace C.isRhom C.k (stepTwin fr) = false := by
        cases h : inRefFace C.isRhom C.k (stepTwin fr)
        · rfl
        · exfalso
          have hk1 : 1 ≤ C.k := by have := C.hk; omega
          obtain ⟨i, hi⟩ := (inRefFace_extBdry_iff C.isRhom hk1 fr).mp ⟨hfr, h⟩
          exact hb ⟨⟨i.val, by rw [qLen_eq_refBdryLen C]; exact i.isLt⟩, hi⟩
      .ext (stepTwin fr) htw

lemma gluedTwin_phys_bdry {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length) :
    gluedTwin P (.phys (bdryPhysDart P i)) =
      .ext (extBdryDart C.isRhom C.k i.val)
        ((inRefFace_extBdry_iff C.isRhom (by have := C.hk; omega) _).mpr
          ⟨⟨i.val, by rw [← qLen_eq_refBdryLen C]; exact i.isLt⟩, rfl⟩).1 := by
  have hex : ∃ j : Fin C.Q.length, (bdryPhysDart P i).u = C.Q[j] ∧ (bdryPhysDart P i).v = C.Q[nextFin j] :=
    ⟨i, rfl, rfl⟩
  unfold gluedTwin; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hij : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp hex.choose_spec.1.symm)
  simp only [hij]

lemma gluedTwin_ext_bdry {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    (hfr : inRefFace C.isRhom C.k (extBdryDart C.isRhom C.k i.val) = false) :
    gluedTwin P (.ext (extBdryDart C.isRhom C.k i.val) hfr) = .phys (bdryPhysDart P i) := by
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  have hex : ∃ j : Fin C.Q.length, extBdryDart C.isRhom C.k i.val = extBdryDart C.isRhom C.k j.val := ⟨i, rfl⟩
  unfold gluedTwin; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have htw : (bdryEis C.isRhom C.k i.val, bdryDir C.isRhom C.k i.val) =
      (bdryEis C.isRhom C.k hex.choose.val, bdryDir C.isRhom C.k hex.choose.val) := by
    have h1 := congrArg stepTwin hex.choose_spec
    unfold extBdryDart at h1
    rwa [stepTwin_invol, stepTwin_invol] at h1
  have hij : hex.choose = i := Fin.ext (bdryEis_inj C.isRhom hk1
    (by rw [← qLen_eq_refBdryLen C]; exact hex.choose.isLt)
    (by rw [← qLen_eq_refBdryLen C]; exact i.isLt) (congrArg Prod.fst htw).symm)
  simp only [hij]

lemma gluedTwin_phys_int {C : ContainerData} (P : PhysicalComplex C) (d : PhysDart C P)
    (hnb : s(d.u, d.v) ∉ polyEdgeSet C.Q) :
    ∃ d' : PhysDart C P, gluedTwin P (.phys d) = .phys d' ∧ d'.u = d.v ∧ d'.v = d.u := by
  have hnb' : ¬ ∃ i : Fin C.Q.length, d.u = C.Q[i] ∧ d.v = C.Q[nextFin i] := fun h =>
    hnb ((physDart_bdry_iff d).mpr h)
  unfold gluedTwin; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hnb')]
  exact ⟨_, rfl, rfl, rfl⟩

lemma gluedTwin_ext_int {C : ContainerData} (P : PhysicalComplex C) {fr : DevFrame}
    (hfr : inRefFace C.isRhom C.k fr = false) (htw : inRefFace C.isRhom C.k (stepTwin fr) = false) :
    gluedTwin P (.ext fr hfr) = .ext (stepTwin fr) htw := by
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  have hnb : ¬ ∃ i : Fin C.Q.length, fr = extBdryDart C.isRhom C.k i.val := by
    rintro ⟨i, rfl⟩
    have h1 := ((inRefFace_extBdry_iff C.isRhom hk1 _).mpr
      ⟨⟨i.val, by rw [← qLen_eq_refBdryLen C]; exact i.isLt⟩, rfl⟩).2
    rw [h1] at htw; exact Bool.noConfusion htw
  unfold gluedTwin; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hnb)]

/-- Glued `DartTri` on `GluedDart C P` and `GluedVert C`. -/
noncomputable def gluedDartTri {C : ContainerData} (P : PhysicalComplex C) :
    DartTri (GluedDart C P) (GluedVert C) where
  vert := fun
    | .phys d => .phys d.u d.u_mem
    | .ext fr _ => eisToVert C fr.1
  twin := gluedTwin P
  nextF := fun
    | .phys d => .phys d.nextF
    | .ext fr hfr => .ext (stepNextF fr) (by rw [inRefFace_stepNextF]; exact hfr)
  twin_invol := fun x => by
    cases x with
    | phys d =>
      by_cases hb : s(d.u, d.v) ∈ polyEdgeSet C.Q
      · obtain ⟨i, hu, hv⟩ := (physDart_bdry_iff d).mp hb
        have hdeq : d = bdryPhysDart P i := bdryPhysDart_unique P i d hu hv
        subst hdeq
        rw [gluedTwin_phys_bdry, gluedTwin_ext_bdry]
      · obtain ⟨d', hd', hu', hv'⟩ := gluedTwin_phys_int P d hb
        rw [hd']
        have hnb' : s(d'.u, d'.v) ∉ polyEdgeSet C.Q := by rw [hu', hv', Sym2.eq_swap]; exact hb
        obtain ⟨d'', hd'', hu'', hv''⟩ := gluedTwin_phys_int P d' hnb'
        rw [hd'']; congr 1
        apply PhysDart.ext
        · exact hu''.trans hv'
        · exact hv''.trans hu'
        · have h1 := d''.nextNbr_eq; rw [hu''.trans hv', hv''.trans hu'] at h1
          exact h1.symm.trans d.nextNbr_eq
    | ext fr hfr =>
      by_cases htw : inRefFace C.isRhom C.k (stepTwin fr) = false
      · rw [gluedTwin_ext_int P hfr htw, gluedTwin_ext_int P htw (by rw [stepTwin_invol]; exact hfr)]
        simp only [stepTwin_invol]
      · have htw_t : inRefFace C.isRhom C.k (stepTwin fr) = true := by
          cases h : inRefFace C.isRhom C.k (stepTwin fr) <;> simp_all
        have hk1 : 1 ≤ C.k := by have := C.hk; omega
        obtain ⟨i, hi⟩ := (inRefFace_extBdry_iff C.isRhom hk1 fr).mp ⟨hfr, htw_t⟩
        have hi' : i.val < C.Q.length := by rw [qLen_eq_refBdryLen C]; exact i.isLt
        subst hi
        rw [gluedTwin_ext_bdry P ⟨i.val, hi'⟩ hfr, gluedTwin_phys_bdry P ⟨i.val, hi'⟩]
  twin_ne := fun x => by
    cases x with
    | phys d =>
      by_cases hb : s(d.u, d.v) ∈ polyEdgeSet C.Q
      · obtain ⟨i, hu, hv⟩ := (physDart_bdry_iff d).mp hb
        have hdeq := bdryPhysDart_unique P i d hu hv
        rw [hdeq, gluedTwin_phys_bdry]; intro h; cases h
      · obtain ⟨d', hd', hu', _⟩ := gluedTwin_phys_int P d hb
        rw [hd']; intro h
        have hdeq : d' = d := GluedDart.phys.inj h
        exact d.ne_uv (hu'.symm.trans (congrArg PhysDart.u hdeq)).symm
    | ext fr hfr =>
      by_cases htw : inRefFace C.isRhom C.k (stepTwin fr) = false
      · rw [gluedTwin_ext_int P hfr htw]; intro h
        have hfeq := GluedDart.ext.inj h
        have hd := congrArg Prod.snd hfeq; unfold stepTwin at hd; dsimp only at hd
        rcases fr with ⟨_, d⟩; dsimp only at hd; fin_cases d <;> simp at hd
      · have htw_t : inRefFace C.isRhom C.k (stepTwin fr) = true := by
          cases h : inRefFace C.isRhom C.k (stepTwin fr) <;> simp_all
        obtain ⟨i, hi⟩ := (inRefFace_extBdry_iff C.isRhom (by have := C.hk; omega) fr).mp ⟨hfr, htw_t⟩
        subst hi
        rw [gluedTwin_ext_bdry P ⟨i.val, by rw [qLen_eq_refBdryLen C]; exact i.isLt⟩ hfr]
        intro h; cases h
  nextF_cube := fun x => by
    cases x with
    | phys d => dsimp only; rw [d.nextF_cube]
    | ext fr hfr => dsimp only; simp only [stepNextF_cube]
  nextF_ne := fun x => by
    cases x with
    | phys d => intro h; exact d.nextF_ne (GluedDart.phys.inj h)
    | ext fr hfr => intro h; have hd := congrArg Prod.snd (GluedDart.ext.inj h)
                    unfold stepNextF at hd; dsimp only at hd
                    rcases fr with ⟨_, d⟩; dsimp only at hd; fin_cases d <;> simp at hd
  vert_nextF := fun x => by
    have hk1 : 1 ≤ C.k := by have := C.hk; omega
    cases x with
    | phys d =>
      dsimp only [PhysDart.nextF]
      by_cases hb : s(d.u, d.v) ∈ polyEdgeSet C.Q
      · obtain ⟨i, hu, hv⟩ := (physDart_bdry_iff d).mp hb
        have hdeq := bdryPhysDart_unique P i d hu hv
        rw [hdeq, gluedTwin_phys_bdry]
        change GluedVert.phys C.Q[nextFin i] _ = eisToVert C (extBdryDart C.isRhom C.k i.val).1
        have hpos : (extBdryDart C.isRhom C.k i.val).1 = bdryEis C.isRhom C.k (nextFin i).val := by
          unfold extBdryDart stepTwin; dsimp only
          rw [bdryEis_step C.isRhom hk1 (by rw [← qLen_eq_refBdryLen C]; exact i.isLt)]
          congr 1; unfold nextFin; dsimp only; exact congrArg (fun n => (i.val + 1) % n) (qLen_eq_refBdryLen C).symm
        rw [hpos, eisToVert_bdry]
      · obtain ⟨d', hd', hu', _⟩ := gluedTwin_phys_int P d hb
        rw [hd']; dsimp only; simp only [hu']
    | ext fr hfr =>
      dsimp only
      by_cases htw : inRefFace C.isRhom C.k (stepTwin fr) = false
      · rw [gluedTwin_ext_int P hfr htw]; rfl
      · have htw_t : inRefFace C.isRhom C.k (stepTwin fr) = true := by
          cases h : inRefFace C.isRhom C.k (stepTwin fr) <;> simp_all
        obtain ⟨i, hi⟩ := (inRefFace_extBdry_iff C.isRhom hk1 fr).mp ⟨hfr, htw_t⟩
        have hi' : i.val < C.Q.length := by rw [qLen_eq_refBdryLen C]; exact i.isLt
        subst hi
        rw [gluedTwin_ext_bdry P ⟨i.val, hi'⟩ hfr]
        have hpos : (stepNextF (extBdryDart C.isRhom C.k i.val)).1 = bdryEis C.isRhom C.k i.val := by
          unfold extBdryDart stepNextF stepTwin; dsimp only
          rw [eAdd_assoc, unitVec_opp, eAdd_zero]
        rw [hpos]
        exact eisToVert_bdry C ⟨i.val, hi'⟩

/-! ### Part 2: Vertex degrees, cyclic `rotV` orbits, `PlaneTri`, and simplicity -/

/-- Exact degree of every vertex in `gluedDartTri P`. -/
noncomputable def gluedDeg {C : ContainerData} (P : PhysicalComplex C) : GluedVert C → ℕ
  | .phys v _ =>
    if h : ∃ i : Fin C.Q.length, v = C.Q[i] then
      (facesAt P v).card + (6 - refT C h.choose)
    else
      (nbrs P v).card
  | .ext _ _ => 6

lemma gluedDeg_ext {C : ContainerData} (P : PhysicalComplex C) {p : Eis}
    (hp : inRefVert C.isRhom C.k p = false) :
    gluedDeg P (.ext p hp) = 6 := rfl

lemma gluedDeg_int {C : ContainerData} (P : PhysicalComplex C) {v : Pt} (hv : v ∈ C.V)
    (hnotQ : v ∉ C.Q.toFinset) :
    gluedDeg P (.phys v hv) = (nbrs P v).card := by
  have hno : ¬ ∃ i : Fin C.Q.length, v = C.Q[i] := by
    rintro ⟨i, rfl⟩; exact hnotQ (List.mem_toFinset.mpr (List.getElem_mem i.isLt))
  unfold gluedDeg; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hno)]

lemma gluedDeg_bdry {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length) :
    gluedDeg P (.phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt)))) =
      (facesAt P C.Q[i]).card + (6 - refT C i) := by
  have hex : ∃ j : Fin C.Q.length, C.Q[i] = C.Q[j] := ⟨i, rfl⟩
  unfold gluedDeg; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hij : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp hex.choose_spec.symm)
  rw [hij]

/-- Physical vertex finset inside `GluedVert C`. -/
noncomputable def gluedPhysV (C : ContainerData) : Finset (GluedVert C) :=
  C.V.attach.image (fun p => GluedVert.phys p.1 p.2)

lemma mem_gluedPhysV_iff (C : ContainerData) (v : GluedVert C) :
    v ∈ gluedPhysV C ↔ ∃ (p : Pt) (hp : p ∈ C.V), v = .phys p hp := by
  unfold gluedPhysV
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

/-- Explicit CCW vertex-star chart `bdryOrbitDart P i : Fin (deg) → GluedDart C P` at boundary
vertex `C.Q[i]`, starting at the reversed incoming exterior dart `extBdryDart (prevFin i)`. -/
noncomputable def bdryOrbitDart {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    (a : ℕ) : GluedDart C P :=
  let v := C.Q[i]
  let eExt := 6 - refT C i
  let dStart : Fin 6 := bdryDir C.isRhom C.k (prevFin i).val + 3
  if h : a < eExt then
    have hk2 : 2 ≤ C.k := by have := C.hk; omega
    have hi_lt : i.val < refBdryLen C.isRhom C.k := by rw [← qLen_eq_refBdryLen C]; exact i.isLt
    have hprev_eq : (prevFin i).val = (i.val + refBdryLen C.isRhom C.k - 1) % refBdryLen C.isRhom C.k := by
      unfold prevFin; dsimp only; exact congrArg (fun n => (i.val + n - 1) % n) (qLen_eq_refBdryLen C)
    have hnf : inRefFace C.isRhom C.k (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a) = false := by
      have hsec := (ext_sector_at_bdry C.isRhom hk2 ⟨i.val, hi_lt⟩).2.1 a h
      dsimp only [dStart]; rwa [hprev_eq]
    .ext (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a) hnf
  else
    let j := a - eExt
    if hj : j < (facesAt P v).card then
      let hfan := boundary_vertex_fan P i
      let hj_prop := hfan.2.2.2.1 j hj
      .phys ⟨v, (nextNbr P v)^[j] C.Q[nextFin i], (nextNbr P v)^[j + 1] C.Q[nextFin i],
        (Finset.mem_filter.mp hj_prop.2.1).1, hj_prop.2.2⟩
    else
      .phys (bdryPhysDart P i)

private lemma bdryOrbitDart_ext {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    {a : ℕ} (ha : a < 6 - refT C i) :
    ∃ hnf, bdryOrbitDart P i a =
      .ext (bdryEis C.isRhom C.k i.val, (bdryDir C.isRhom C.k (prevFin i).val + 3) + Fin.ofNat 6 a) hnf := by
  unfold bdryOrbitDart; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true ha)]
  exact ⟨_, rfl⟩

private lemma bdryOrbitDart_phys {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    {a : ℕ} (ha1 : ¬ a < 6 - refT C i) (ha2 : a - (6 - refT C i) < (facesAt P C.Q[i]).card) :
    ∃ dp : PhysDart C P, bdryOrbitDart P i a = .phys dp ∧
      dp.u = C.Q[i] ∧
      dp.v = (nextNbr P C.Q[i])^[a - (6 - refT C i)] C.Q[nextFin i] ∧
      dp.w = (nextNbr P C.Q[i])^[a - (6 - refT C i) + 1] C.Q[nextFin i] := by
  unfold bdryOrbitDart; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false ha1), dite_eq_left_of_eq_true (eq_true ha2)]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

private lemma fin6_ofNat_add (a b : ℕ) :
    Fin.ofNat 6 a + Fin.ofNat 6 b = Fin.ofNat 6 (a + b) := by
  apply Fin.ext; simp [Fin.val_add, Fin.ofNat, Nat.add_mod]

private lemma glued_rotV_orbit_ext {C : ContainerData} (P : PhysicalComplex C)
    (p : Eis) (hp : inRefVert C.isRhom C.k p = false) :
    1 ≤ gluedDeg P (.ext p hp) ∧ 4 ≤ gluedDeg P (.ext p hp) ∧
    (∃ d : GluedDart C P, (gluedDartTri P).vert d = .ext p hp) ∧
    (∀ d : GluedDart C P, (gluedDartTri P).vert d = .ext p hp →
      (gluedDartTri P).rotV^[gluedDeg P (.ext p hp)] d = d ∧
      (∀ k, 0 < k → k < gluedDeg P (.ext p hp) → (gluedDartTri P).rotV^[k] d ≠ d)) ∧
    (∀ d₁ d₂ : GluedDart C P, (gluedDartTri P).vert d₁ = .ext p hp → (gluedDartTri P).vert d₂ = .ext p hp →
      ∃ k < gluedDeg P (.ext p hp), (gluedDartTri P).rotV^[k] d₁ = d₂) := by
  set T := gluedDartTri P
  have hnf_all : ∀ dir : Fin 6, inRefFace C.isRhom C.k (p, dir) = false := fun dir => by
    unfold inRefFace; rw [hp]; rfl
  have hrot_ext : ∀ (dir : Fin 6),
      T.rotV (.ext (p, dir) (hnf_all dir)) = .ext (p, dir + 1) (hnf_all (dir + 1)) := fun dir => by
    unfold DartTri.rotV DartTri.prevF
    have hnf2 : inRefFace C.isRhom C.k (stepNextF (stepNextF (p, dir))) = false := by
      rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hnf_all dir
    change gluedTwin P (.ext (stepNextF (stepNextF (p, dir))) hnf2) = _
    have htw_eq : stepTwin (stepNextF (stepNextF (p, dir))) = (p, dir + 1) := stepRotV_eq (p, dir)
    have htw_f : inRefFace C.isRhom C.k (stepTwin (stepNextF (stepNextF (p, dir)))) = false := by
      rw [htw_eq]; exact hnf_all (dir + 1)
    rw [gluedTwin_ext_int P hnf2 htw_f]
    simp only [htw_eq]
  have hiter : ∀ (n : ℕ) (dir : Fin 6),
      T.rotV^[n] (.ext (p, dir) (hnf_all dir)) = .ext (p, dir + Fin.ofNat 6 n) (hnf_all (dir + Fin.ofNat 6 n)) := by
    intro n; induction n with
    | zero => intro dir; simp only [Function.iterate_zero, id_eq]; congr 2; fin_cases dir <;> rfl
    | succ n ih =>
      intro dir
      rw [Function.iterate_succ_apply', ih dir, hrot_ext]
      congr 2; apply Fin.ext; simp [Fin.val_add, Fin.ofNat]; omega
  have hchart : ∀ d : GluedDart C P, T.vert d = .ext p hp →
      ∃ dir : Fin 6, d = .ext (p, dir) (hnf_all dir) := by
    intro d hd
    cases d with
    | phys _ => cases hd
    | ext fr hfr =>
      have hp_eq : fr.1 = p := by
        rcases inRefFace_false_vert_fin C hfr with hf | ⟨i, hi⟩
        · change eisToVert C fr.1 = .ext p hp at hd
          rw [eisToVert_ext C hf] at hd; exact GluedVert.ext.inj hd
        · change eisToVert C fr.1 = .ext p hp at hd
          rw [hi, eisToVert_bdry C i] at hd; cases hd
      exact ⟨fr.2, by cases fr; dsimp only at hp_eq; subst hp_eq; rfl⟩
  refine ⟨by rw [gluedDeg_ext]; omega, by rw [gluedDeg_ext]; omega, ⟨.ext (p, 0) (hnf_all 0), eisToVert_ext C hp⟩, ?_, ?_⟩
  · intro d hd; obtain ⟨dir, rfl⟩ := hchart d hd
    rw [gluedDeg_ext]
    refine ⟨by rw [hiter 6 dir]; congr 2; fin_cases dir <;> rfl, fun k hk0 hk6 heq => ?_⟩
    rw [hiter k dir] at heq
    have hdir := congrArg Prod.snd (GluedDart.ext.inj heq)
    have hval := congrArg Fin.val hdir; simp [Fin.val_add, Fin.ofNat] at hval; omega
  · intro d₁ d₂ h1 h2
    obtain ⟨dir1, rfl⟩ := hchart d₁ h1
    obtain ⟨dir2, rfl⟩ := hchart d₂ h2
    rw [gluedDeg_ext]
    refine ⟨(dir2.val + 6 - dir1.val) % 6, Nat.mod_lt _ (by decide), ?_⟩
    rw [hiter]; congr 2; fin_cases dir1 <;> fin_cases dir2 <;> decide

private lemma bdryOrbitDart_vert {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    (hv : C.Q[i] ∈ C.V) (a : ℕ) (ha : a < (facesAt P C.Q[i]).card + (6 - refT C i)) :
    (gluedDartTri P).vert (bdryOrbitDart P i a) = .phys C.Q[i] hv := by
  by_cases h1 : a < 6 - refT C i
  · obtain ⟨_, hbd⟩ := bdryOrbitDart_ext P i h1
    rw [hbd]; exact eisToVert_bdry C i
  · obtain ⟨dp, hbd, hdu, _, _⟩ := bdryOrbitDart_phys P i h1 (by omega)
    rw [hbd]; change GluedVert.phys dp.u dp.u_mem = _; simp only [hdu]

private lemma bdryOrbitDart_step {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    (a : ℕ) (ha : a < (facesAt P C.Q[i]).card + (6 - refT C i)) :
    (gluedDartTri P).rotV (bdryOrbitDart P i a) =
      bdryOrbitDart P i ((a + 1) % ((facesAt P C.Q[i]).card + (6 - refT C i))) := by
  set T := gluedDartTri P
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  have hk2 : 2 ≤ C.k := by have := C.hk; omega
  have hQ3 : 3 ≤ C.Q.length := C.hstar.len_ge
  set m := (facesAt P C.Q[i]).card
  set t := refT C i
  set eExt := 6 - t
  have hfan := boundary_vertex_fan P i
  have hm1 : 1 ≤ m := hfan.1
  have ht_bnds : 1 ≤ t ∧ t ≤ 3 := by unfold t refT; split_ifs <;> omega
  have heExt_bnds : 3 ≤ eExt ∧ eExt ≤ 5 := by omega
  have hi_eis : i.val < refBdryLen C.isRhom C.k := by rw [← qLen_eq_refBdryLen C]; exact i.isLt
  have hprev_eq : (prevFin i).val = (i.val + refBdryLen C.isRhom C.k - 1) % refBdryLen C.isRhom C.k := by
    unfold prevFin; dsimp only; exact congrArg (fun n => (i.val + n - 1) % n) (qLen_eq_refBdryLen C)
  have hsec := ext_sector_at_bdry C.isRhom hk2 ⟨i.val, hi_eis⟩
  set dStart : Fin 6 := bdryDir C.isRhom C.k (prevFin i).val + 3
  have hdStart_eq : dStart = bdryDir C.isRhom C.k ((i.val + refBdryLen C.isRhom C.k - 1) % refBdryLen C.isRhom C.k) + 3 := by
    dsimp only [dStart]; rw [hprev_eq]
  by_cases h1 : a + 1 < eExt
  · have ha_lt : a < eExt := by omega
    have hmod : (a + 1) % (m + eExt) = a + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    obtain ⟨hnf1, hbd1⟩ := bdryOrbitDart_ext P i ha_lt
    obtain ⟨hnf2, hbd2⟩ := bdryOrbitDart_ext P i h1
    rw [hbd1, hbd2]
    unfold DartTri.rotV DartTri.prevF
    have hnf_pf : inRefFace C.isRhom C.k (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a))) = false := by
      rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hnf1
    change gluedTwin P (.ext (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a))) hnf_pf) = _
    have htw_eq : stepTwin (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a))) =
        (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 (a + 1)) := by
      refine (stepRotV_eq _).trans ?_
      congr 1; rw [add_assoc]; exact congrArg (dStart + ·) (fin6_ofNat_add a 1)
    have htw_f : inRefFace C.isRhom C.k (stepTwin (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a)))) = false := by
      rw [htw_eq]; exact hnf2
    rw [gluedTwin_ext_int P hnf_pf htw_f]; simp only [htw_eq]; rfl
  · by_cases h2 : a < eExt
    · have ha_eq : a + 1 = eExt := by omega
      have hmod : (a + 1) % (m + eExt) = eExt := by rw [ha_eq]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      obtain ⟨hnf1, hbd1⟩ := bdryOrbitDart_ext P i h2
      obtain ⟨dp2, hbd2, hdu2, hdv2, _⟩ := bdryOrbitDart_phys P i (lt_irrefl eExt) (by rw [Nat.sub_self]; omega)
      rw [hbd1, hbd2]
      unfold DartTri.rotV DartTri.prevF
      have hnf_pf : inRefFace C.isRhom C.k (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a))) = false := by
        rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hnf1
      change gluedTwin P (.ext (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a))) hnf_pf) = _
      have hpf_eq : stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a)) =
          extBdryDart C.isRhom C.k i.val := by
        apply (Function.LeftInverse.injective stepTwin_invol)
        refine (stepRotV_eq _).trans ?_
        unfold extBdryDart; rw [stepTwin_invol]
        congr 1; dsimp only; rw [hsec.1, ← hdStart_eq]
        change dStart + Fin.ofNat 6 a + 1 = dStart + Fin.ofNat 6 eExt
        rw [add_assoc, ← ha_eq]; exact congrArg (dStart + ·) (fin6_ofNat_add a 1)
      have hgl : gluedTwin P (.ext (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a))) hnf_pf) =
          .phys (bdryPhysDart P i) := by
        have hnf_b : inRefFace C.isRhom C.k (extBdryDart C.isRhom C.k i.val) = false := by
          rw [← hpf_eq]; exact hnf_pf
        have hdeq : (GluedDart.ext (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 a))) hnf_pf : GluedDart C P) =
            .ext (extBdryDart C.isRhom C.k i.val) hnf_b := by simp only [hpf_eq]
        rw [hdeq]; exact gluedTwin_ext_bdry P i hnf_b
      rw [hgl]; congr 1
      rw [Nat.sub_self] at hdv2
      exact (bdryPhysDart_unique P i dp2 hdu2 hdv2).symm
    · set j := a - eExt
      have hj_lt : j < m := by omega
      obtain ⟨dp1, hbd1, hdu1, hdv1, hdw1⟩ := bdryOrbitDart_phys P i h2 hj_lt
      by_cases hlast : j + 1 < m
      · have hmod : (a + 1) % (m + eExt) = a + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        obtain ⟨dp2, hbd2, hdu2, hdv2, hdw2⟩ := bdryOrbitDart_phys P i (a := a + 1) (by omega) (by omega)
        rw [hbd1, hbd2]
        unfold DartTri.rotV DartTri.prevF
        change gluedTwin P (.phys dp1.nextF.nextF) = .phys dp2
        have hnb : s(dp1.nextF.nextF.u, dp1.nextF.nextF.v) ∉ polyEdgeSet C.Q := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
          rw [Sym2.eq_iff] at hr
          change (C.Q[r] = dp1.w ∧ C.Q[nextFin r] = dp1.u) ∨ (C.Q[r] = dp1.u ∧ C.Q[nextFin r] = dp1.w) at hr
          rw [hdu1, hdw1] at hr
          have hne_start : (nextNbr P C.Q[i])^[j + 1] C.Q[nextFin i] ≠ C.Q[nextFin i] := by
            intro heq
            have h1' := hfan.2.2.2.2.1 ⟨j + 1, by omega⟩ ⟨0, by omega⟩ heq
            have h2' := congrArg Fin.val h1'; dsimp only at h2'; omega
          have hne_end : (nextNbr P C.Q[i])^[j + 1] C.Q[nextFin i] ≠ C.Q[prevFin i] := by
            intro heq
            have h1' := hfan.2.2.2.2.1 ⟨j + 1, by omega⟩ ⟨m, by omega⟩ (heq.trans hfan.2.2.1.symm)
            have h2' := congrArg Fin.val h1'; dsimp only at h2'; omega
          rcases hr with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · have hri : nextFin r = i := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp h2')
            have hrp : r = prevFin i := by
              rw [← hri]; ext; dsimp only [prevFin, nextFin]
              by_cases hl : r.val + 1 < C.Q.length
              · rw [Nat.mod_eq_of_lt hl, show r.val + 1 + C.Q.length - 1 = r.val + C.Q.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
              · have : r.val + 1 = C.Q.length := by have := r.isLt; omega
                rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length)]; omega
            exact hne_end (h1'.symm.trans (by rw [hrp]))
          · have hri : r = i := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp h1')
            exact hne_start (h2'.symm.trans (by rw [hri]))
        obtain ⟨d', hd', hu', hv'⟩ := gluedTwin_phys_int P dp1.nextF.nextF hnb
        rw [hd']; congr 1
        have hsub : a + 1 - eExt = j + 1 := by omega
        have hdu' : d'.u = C.Q[i] := hu'.trans hdu1
        have hdv' : d'.v = (nextNbr P C.Q[i])^[j + 1] C.Q[nextFin i] := hv'.trans hdw1
        have hdv2' : dp2.v = (nextNbr P C.Q[i])^[j + 1] C.Q[nextFin i] := by
          change dp2.v = (nextNbr P C.Q[i])^[a + 1 - eExt] C.Q[nextFin i] at hdv2
          rwa [hsub] at hdv2
        have hdw2' : dp2.w = (nextNbr P C.Q[i])^[j + 2] C.Q[nextFin i] := by
          change dp2.w = (nextNbr P C.Q[i])^[a + 1 - eExt + 1] C.Q[nextFin i] at hdw2
          rwa [hsub] at hdw2
        apply PhysDart.ext
        · exact hdu'.trans hdu2.symm
        · exact hdv'.trans hdv2'.symm
        · have h1' := d'.nextNbr_eq
          rw [hdu', hdv'] at h1'
          have hiter : nextNbr P C.Q[i] ((nextNbr P C.Q[i])^[j + 1] C.Q[nextFin i]) =
              (nextNbr P C.Q[i])^[j + 2] C.Q[nextFin i] :=
            (Function.iterate_succ_apply' (nextNbr P C.Q[i]) (j + 1) C.Q[nextFin i]).symm
          exact (h1'.symm.trans hiter).trans hdw2'.symm
      · have ha_last : a + 1 = m + eExt := by omega
        rw [ha_last, Nat.mod_self]
        obtain ⟨hnf0, hbd0⟩ := bdryOrbitDart_ext P i (by omega : 0 < eExt)
        rw [hbd1, hbd0]
        unfold DartTri.rotV DartTri.prevF
        change gluedTwin P (.phys dp1.nextF.nextF) = _
        have hj1 : j + 1 = m := by omega
        have hprev_next : nextFin (prevFin i) = i := by
          ext; dsimp only [nextFin, prevFin]
          by_cases h0 : i.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length),
                show C.Q.length - 1 + 1 = C.Q.length by omega, Nat.mod_self]
          · rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.Q.length),
                show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hdp_eq : dp1.nextF.nextF = bdryPhysDart P (prevFin i) :=
          bdryPhysDart_unique P (prevFin i) dp1.nextF.nextF
            (by change dp1.w = _; rw [hdw1, hj1]; exact hfan.2.2.1)
            (by change dp1.u = _; rw [hdu1]; simp only [hprev_next])
        rw [hdp_eq, gluedTwin_phys_bdry P (prevFin i)]
        have hext_eq : extBdryDart C.isRhom C.k (prevFin i).val =
            (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 0) := by
          unfold extBdryDart stepTwin; dsimp only
          refine Prod.ext ?_ (by dsimp only [dStart]; generalize bdryDir C.isRhom C.k (prevFin i).val = dd; fin_cases dd <;> rfl)
          rw [bdryEis_step C.isRhom hk1 (by rw [← qLen_eq_refBdryLen C]; exact (prevFin i).isLt)]
          have hnp := congrArg Fin.val hprev_next
          unfold nextFin at hnp; dsimp only at hnp
          rw [congrArg (fun n => ((prevFin i).val + 1) % n) (qLen_eq_refBdryLen C).symm, hnp]
        simp only [hext_eq]; rfl

private lemma bdryOrbitDart_inj {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    (a b : ℕ) (ha : a < (facesAt P C.Q[i]).card + (6 - refT C i))
    (hb : b < (facesAt P C.Q[i]).card + (6 - refT C i))
    (heq : bdryOrbitDart P i a = bdryOrbitDart P i b) : a = b := by
  set m := (facesAt P C.Q[i]).card
  set eExt := 6 - refT C i
  have hfan := boundary_vertex_fan P i
  by_cases ha1 : a < eExt <;> by_cases hb1 : b < eExt
  · obtain ⟨_, h1⟩ := bdryOrbitDart_ext P i ha1
    obtain ⟨_, h2⟩ := bdryOrbitDart_ext P i hb1
    rw [h1, h2] at heq
    have hdir := congrArg Prod.snd (GluedDart.ext.inj heq)
    have hfin : Fin.ofNat 6 a = Fin.ofNat 6 b := add_left_cancel hdir
    have hval := congrArg Fin.val hfin
    have he6 : eExt ≤ 6 := by omega
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : a < 6), Nat.mod_eq_of_lt (by omega : b < 6)] at hval
    exact hval
  · obtain ⟨_, h1⟩ := bdryOrbitDart_ext P i ha1
    obtain ⟨_, h2, _, _, _⟩ := bdryOrbitDart_phys P i hb1 (by omega)
    rw [h1, h2] at heq; cases heq
  · obtain ⟨_, h1, _, _, _⟩ := bdryOrbitDart_phys P i ha1 (by omega)
    obtain ⟨_, h2⟩ := bdryOrbitDart_ext P i hb1
    rw [h1, h2] at heq; cases heq
  · obtain ⟨dp1, h1, _, hdv1, _⟩ := bdryOrbitDart_phys P i ha1 (by omega)
    obtain ⟨dp2, h2, _, hdv2, _⟩ := bdryOrbitDart_phys P i hb1 (by omega)
    rw [h1, h2] at heq
    have hv' : (nextNbr P C.Q[i])^[a - eExt] C.Q[nextFin i] = (nextNbr P C.Q[i])^[b - eExt] C.Q[nextFin i] :=
      hdv1.symm.trans ((congrArg PhysDart.v (GluedDart.phys.inj heq)).trans hdv2)
    have hinj := hfan.2.2.2.2.1 ⟨a - eExt, by omega⟩ ⟨b - eExt, by omega⟩ hv'
    have := congrArg Fin.val hinj; dsimp only at this; omega

private lemma bdryOrbitDart_surj {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length)
    (hv : C.Q[i] ∈ C.V) (d : GluedDart C P) (hd : (gluedDartTri P).vert d = .phys C.Q[i] hv) :
    ∃ a < (facesAt P C.Q[i]).card + (6 - refT C i), d = bdryOrbitDart P i a := by
  have hk2 : 2 ≤ C.k := by have := C.hk; omega
  set m := (facesAt P C.Q[i]).card
  set t := refT C i
  set eExt := 6 - t
  have hfan := boundary_vertex_fan P i
  have hm1 : 1 ≤ m := hfan.1
  have ht_bnds : 1 ≤ t ∧ t ≤ 3 := by unfold t refT; split_ifs <;> omega
  have heExt_bnds : 3 ≤ eExt ∧ eExt ≤ 5 := by omega
  have hi_eis : i.val < refBdryLen C.isRhom C.k := by rw [← qLen_eq_refBdryLen C]; exact i.isLt
  have hprev_eq : (prevFin i).val = (i.val + refBdryLen C.isRhom C.k - 1) % refBdryLen C.isRhom C.k := by
    unfold prevFin; dsimp only; exact congrArg (fun n => (i.val + n - 1) % n) (qLen_eq_refBdryLen C)
  have hsec := ext_sector_at_bdry C.isRhom hk2 ⟨i.val, hi_eis⟩
  set dStart : Fin 6 := bdryDir C.isRhom C.k (prevFin i).val + 3
  have hdStart_eq : dStart = bdryDir C.isRhom C.k ((i.val + refBdryLen C.isRhom C.k - 1) % refBdryLen C.isRhom C.k) + 3 := by
    dsimp only [dStart]; rw [hprev_eq]
  cases d with
  | phys dp =>
    have hdu : dp.u = C.Q[i] := GluedVert.phys.inj hd
    have hvnbr : dp.v ∈ nbrs P C.Q[i] := Finset.mem_filter.mpr
      ⟨dp.v_mem, hdu ▸ dp.edge_mem⟩
    rw [hfan.2.2.2.2.2.1] at hvnbr
    rcases Finset.mem_image.mp hvnbr with ⟨j, _, hj⟩
    have hj_lt : j.val < m := by
      by_contra hge
      have hjm : j.val = m := by have := j.isLt; omega
      rw [hjm, hfan.2.2.1] at hj
      have hprev_next : nextFin (prevFin i) = i := by
        ext; dsimp only [nextFin, prevFin]
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length),
              show C.Q.length - 1 + 1 = C.Q.length by omega, Nat.mod_self]
        · rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.Q.length),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      have hface : ({C.Q[prevFin i], C.Q[nextFin (prevFin i)], dp.w} : Finset Pt) ∈ P.K.faces := by
        convert dp.hface using 1; rw [hdu, ← hj]; simp only [hprev_next]; ext x; simp; tauto
      have hpos := P.hbdry_face_ccw (prevFin i) dp.w hface
      have hccw := dp.hccw; rw [hdu, ← hj] at hccw
      simp only [hprev_next] at hpos
      unfold cross2 at hpos hccw; linarith
    refine ⟨eExt + j.val, by omega, ?_⟩
    obtain ⟨dp2, hbd2, hdu2, hdv2, hdw2⟩ := bdryOrbitDart_phys P i (a := eExt + j.val) (by omega) (by rw [Nat.add_sub_cancel_left]; exact hj_lt)
    rw [hbd2]; congr 1; apply PhysDart.ext
    · exact hdu.trans hdu2.symm
    · rw [Nat.add_sub_cancel_left] at hdv2; exact hj.symm.trans hdv2.symm
    · rw [Nat.add_sub_cancel_left] at hdw2
      have h1' := dp.nextNbr_eq; rw [hdu, ← hj] at h1'
      have hiter : nextNbr P C.Q[i] ((nextNbr P C.Q[i])^[j.val] C.Q[nextFin i]) =
          (nextNbr P C.Q[i])^[j.val + 1] C.Q[nextFin i] :=
        (Function.iterate_succ_apply' (nextNbr P C.Q[i]) j.val C.Q[nextFin i]).symm
      exact (h1'.symm.trans hiter).trans hdw2.symm
  | ext fr hfr =>
    have hpos : fr.1 = bdryEis C.isRhom C.k i.val := by
      rcases inRefFace_false_vert_fin C hfr with hf | ⟨r, hr⟩
      · change eisToVert C fr.1 = .phys C.Q[i] hv at hd
        rw [eisToVert_ext C hf] at hd; cases hd
      · change eisToVert C fr.1 = .phys C.Q[i] hv at hd
        rw [hr, eisToVert_bdry C r] at hd
        have hri : r = i := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp (GluedVert.phys.inj hd))
        rw [hr, hri]
    set s := (fr.2.val + 6 - dStart.val) % 6
    have hs6 : s < 6 := Nat.mod_lt _ (by decide)
    have hdir : fr.2 = dStart + Fin.ofNat 6 s := by
      have h1 := fr.2.isLt; have h2 := dStart.isLt
      have hmod : (dStart.val + s) % 6 = fr.2.val := by
        dsimp only [s]
        have hsum : dStart.val + (fr.2.val + 6 - dStart.val) = fr.2.val + 6 := by omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
      apply Fin.ext
      rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hs6, hmod]
    have hs_lt : s < eExt := by
      by_contra hge
      have hst : s - eExt < t := by omega
      have hdir2 : fr.2 = bdryDir C.isRhom C.k i.val + Fin.ofNat 6 (s - eExt) := by
        rw [hdir, hsec.1, ← hdStart_eq]
        change dStart + Fin.ofNat 6 s = dStart + Fin.ofNat 6 eExt + Fin.ofNat 6 (s - eExt)
        rw [add_assoc dStart, fin6_ofNat_add, Nat.add_sub_of_le (by omega)]
      have htr := hsec.2.2.2 (s - eExt) hst
      rw [← hdir2, ← hpos] at htr
      rw [htr] at hfr; exact Bool.noConfusion hfr
    refine ⟨s, by omega, ?_⟩
    obtain ⟨_, hbd⟩ := bdryOrbitDart_ext P i hs_lt
    rw [hbd]; congr 1; exact Prod.ext hpos hdir

private lemma glued_rotV_orbit_bdry {C : ContainerData} (P : PhysicalComplex C)
    (i : Fin C.Q.length) (hv : C.Q[i] ∈ C.V) :
    1 ≤ gluedDeg P (.phys C.Q[i] hv) ∧ 4 ≤ gluedDeg P (.phys C.Q[i] hv) ∧
    (∃ d : GluedDart C P, (gluedDartTri P).vert d = .phys C.Q[i] hv) ∧
    (∀ d : GluedDart C P, (gluedDartTri P).vert d = .phys C.Q[i] hv →
      (gluedDartTri P).rotV^[gluedDeg P (.phys C.Q[i] hv)] d = d ∧
      (∀ k, 0 < k → k < gluedDeg P (.phys C.Q[i] hv) → (gluedDartTri P).rotV^[k] d ≠ d)) ∧
    (∀ d₁ d₂ : GluedDart C P, (gluedDartTri P).vert d₁ = .phys C.Q[i] hv → (gluedDartTri P).vert d₂ = .phys C.Q[i] hv →
      ∃ k < gluedDeg P (.phys C.Q[i] hv), (gluedDartTri P).rotV^[k] d₁ = d₂) := by
  set T := gluedDartTri P
  set m := (facesAt P C.Q[i]).card
  set t := refT C i
  set eExt := 6 - t
  have hdeg_eq : gluedDeg P (.phys C.Q[i] hv) = m + eExt := gluedDeg_bdry P i
  have hm1 : 1 ≤ m := (boundary_vertex_fan P i).1
  have ht_bnds : 1 ≤ t ∧ t ≤ 3 := by unfold t refT; split_ifs <;> omega
  have heExt_bnds : 3 ≤ eExt ∧ eExt ≤ 5 := by omega
  have horb_iter : ∀ k : ℕ, ∀ a < m + eExt,
      T.rotV^[k] (bdryOrbitDart P i a) = bdryOrbitDart P i ((a + k) % (m + eExt)) := by
    intro k; induction k with
    | zero => intro a ha; simp [Nat.mod_eq_of_lt ha]
    | succ k ih =>
      intro a ha
      rw [Function.iterate_succ_apply', ih a ha, bdryOrbitDart_step P i _ (Nat.mod_lt _ (by omega))]
      congr 1
      rw [show a + (k + 1) = (a + k) + 1 by omega]
      calc ((a + k) % (m + eExt) + 1) % (m + eExt)
          = (((a + k) % (m + eExt)) % (m + eExt) + 1 % (m + eExt)) % (m + eExt) := Nat.add_mod _ _ _
        _ = ((a + k) % (m + eExt) + 1 % (m + eExt)) % (m + eExt) := by rw [Nat.mod_mod]
        _ = (a + k + 1) % (m + eExt) := (Nat.add_mod _ _ _).symm
  rw [hdeg_eq]
  refine ⟨by omega, by omega, ⟨bdryOrbitDart P i 0, bdryOrbitDart_vert P i hv 0 (by omega)⟩, ?_, ?_⟩
  · intro d hd; obtain ⟨a, ha, rfl⟩ := bdryOrbitDart_surj P i hv d hd
    have ha' : a < m + eExt := ha
    refine ⟨by rw [horb_iter (m + eExt) a ha', Nat.add_mod_right, Nat.mod_eq_of_lt ha'], fun k hk0 hklt heq => ?_⟩
    rw [horb_iter k a ha'] at heq
    have hmod := bdryOrbitDart_inj P i _ _ (Nat.mod_lt _ (by omega)) ha' heq
    by_cases hlt : a + k < m + eExt
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · rw [show a + k = (a + k - (m + eExt)) + (m + eExt) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · intro d₁ d₂ h1 h2
    obtain ⟨a₁, ha1, rfl⟩ := bdryOrbitDart_surj P i hv d₁ h1
    obtain ⟨a₂, ha2, rfl⟩ := bdryOrbitDart_surj P i hv d₂ h2
    have ha1' : a₁ < m + eExt := ha1
    have ha2' : a₂ < m + eExt := ha2
    set k := (a₂ + (m + eExt) - a₁) % (m + eExt)
    refine ⟨k, Nat.mod_lt _ (by omega), ?_⟩
    rw [horb_iter k a₁ ha1']; congr 1
    have h1' : a₁ + k ≡ a₂ [MOD (m + eExt)] := by
      have := Nat.ModEq.add_left a₁ (Nat.mod_modEq (a₂ + (m + eExt) - a₁) (m + eExt))
      rw [show a₁ + (a₂ + (m + eExt) - a₁) = a₂ + (m + eExt) by omega] at this
      exact this.trans (by rw [Nat.ModEq, Nat.add_mod_right])
    exact Eq.trans h1' (Nat.mod_eq_of_lt ha2')

private lemma glued_rotV_orbit_int {C : ContainerData} (P : PhysicalComplex C)
    (v : Pt) (hv : v ∈ C.V) (hQ : v ∉ C.Q.toFinset) :
    1 ≤ gluedDeg P (.phys v hv) ∧ 4 ≤ gluedDeg P (.phys v hv) ∧
    (∃ d : GluedDart C P, (gluedDartTri P).vert d = .phys v hv) ∧
    (∀ d : GluedDart C P, (gluedDartTri P).vert d = .phys v hv →
      (gluedDartTri P).rotV^[gluedDeg P (.phys v hv)] d = d ∧
      (∀ k, 0 < k → k < gluedDeg P (.phys v hv) → (gluedDartTri P).rotV^[k] d ≠ d)) ∧
    (∀ d₁ d₂ : GluedDart C P, (gluedDartTri P).vert d₁ = .phys v hv → (gluedDartTri P).vert d₂ = .phys v hv →
      ∃ k < gluedDeg P (.phys v hv), (gluedDartTri P).rotV^[k] d₁ = d₂) := by
  set T := gluedDartTri P
  have hfan := interior_vertex_fan P hv hQ
  have hdeg_eq : gluedDeg P (.phys v hv) = (nbrs P v).card := gluedDeg_int P hv hQ
  have hd4 : 4 ≤ (nbrs P v).card := hfan.1
  have hnot_bd : ∀ u : Pt, s(v, u) ∉ polyEdgeSet C.Q := fun u he => by
    rcases Finset.mem_image.mp he with ⟨j, _, hj⟩
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hQ (h1 ▸ List.mem_toFinset.mpr (List.getElem_mem j.isLt))
    · exact hQ (h2 ▸ List.mem_toFinset.mpr (List.getElem_mem (nextFin j).isLt))
  have hchart : ∀ d : GluedDart C P, T.vert d = .phys v hv →
      ∃ dp : PhysDart C P, d = .phys dp ∧ dp.u = v ∧ dp.v ∈ nbrs P v := by
    intro d hd
    cases d with
    | phys dp =>
      have hdu : dp.u = v := GluedVert.phys.inj hd
      exact ⟨dp, rfl, hdu, Finset.mem_filter.mpr ⟨dp.v_mem, hdu ▸ dp.edge_mem⟩⟩
    | ext fr hfr =>
      exfalso
      rcases inRefFace_false_vert_fin C hfr with hf | ⟨i, hi⟩
      · change eisToVert C fr.1 = .phys v hv at hd
        rw [eisToVert_ext C hf] at hd; cases hd
      · change eisToVert C fr.1 = .phys v hv at hd
        rw [hi, eisToVert_bdry C i] at hd
        exact hQ (GluedVert.phys.inj hd ▸ List.mem_toFinset.mpr (List.getElem_mem i.isLt))
  have hstep_int : ∀ (u : Pt) (hu : u ∈ nbrs P v),
      let d_u : GluedDart C P := .phys ⟨v, u, nextNbr P v u,
        (Finset.mem_filter.mp (hfan.2.2.1 u hu).2.2.2.1).1, (hfan.2.2.1 u hu).2.2.2.2⟩
      let hu' : nextNbr P v u ∈ nbrs P v := (hfan.2.2.1 u hu).1
      T.rotV d_u = .phys ⟨v, nextNbr P v u, nextNbr P v (nextNbr P v u),
        (Finset.mem_filter.mp (hfan.2.2.1 _ hu').2.2.2.1).1, (hfan.2.2.1 _ hu').2.2.2.2⟩ := by
    intro u hu; dsimp only
    unfold DartTri.rotV DartTri.prevF
    set dp : PhysDart C P := ⟨v, u, nextNbr P v u,
      (Finset.mem_filter.mp (hfan.2.2.1 u hu).2.2.2.1).1, (hfan.2.2.1 u hu).2.2.2.2⟩
    change gluedTwin P (.phys dp.nextF.nextF) = _
    have hnb : s(dp.nextF.nextF.u, dp.nextF.nextF.v) ∉ polyEdgeSet C.Q := by
      dsimp only [PhysDart.nextF, dp]; rw [Sym2.eq_swap]; exact hnot_bd _
    obtain ⟨d', hd', hu', hv'⟩ := gluedTwin_phys_int P dp.nextF.nextF hnb
    rw [hd']; congr 1
    apply PhysDart.ext
    · exact hu'
    · exact hv'
    · have h1 := d'.nextNbr_eq; rw [hu', hv'] at h1; exact h1.symm
  have hiter_int : ∀ (n : ℕ) (u : Pt) (hu : u ∈ nbrs P v),
      have hmem : ∀ m : ℕ, (nextNbr P v)^[m] u ∈ nbrs P v := fun m => by
        induction m with | zero => exact hu | succ m ih => rw [Function.iterate_succ_apply']; exact (hfan.2.2.1 _ ih).1
      T.rotV^[n] (.phys ⟨v, u, nextNbr P v u,
        (Finset.mem_filter.mp (hfan.2.2.1 u hu).2.2.2.1).1, (hfan.2.2.1 u hu).2.2.2.2⟩) =
      .phys ⟨v, (nextNbr P v)^[n] u, nextNbr P v ((nextNbr P v)^[n] u),
        (Finset.mem_filter.mp (hfan.2.2.1 _ (hmem n)).2.2.2.1).1, (hfan.2.2.1 _ (hmem n)).2.2.2.2⟩ := by
    intro n u hu
    have hmem : ∀ m : ℕ, (nextNbr P v)^[m] u ∈ nbrs P v := fun m => by
      induction m with | zero => exact hu | succ m ih => rw [Function.iterate_succ_apply']; exact (hfan.2.2.1 _ ih).1
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstep_int _ (hmem n)]
      congr 1; apply PhysDart.ext
      · rfl
      · dsimp only; rw [Function.iterate_succ_apply']
      · dsimp only; rw [Function.iterate_succ_apply']
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs P v).card)
  rw [hdeg_eq]
  refine ⟨by omega, hd4,
    ⟨.phys ⟨v, u₀, nextNbr P v u₀, (Finset.mem_filter.mp (hfan.2.2.1 u₀ hu₀).2.2.2.1).1,
      (hfan.2.2.1 u₀ hu₀).2.2.2.2⟩, rfl⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨dp, rfl, hdu, hvnbr⟩ := hchart d hd
    have hd_eq : dp = ⟨v, dp.v, nextNbr P v dp.v,
        (Finset.mem_filter.mp (hfan.2.2.1 dp.v hvnbr).2.2.2.1).1, (hfan.2.2.1 dp.v hvnbr).2.2.2.2⟩ := by
      apply PhysDart.ext; exact hdu; rfl; exact (hdu ▸ dp.nextNbr_eq).symm
    rw [hd_eq]
    refine ⟨?_, fun k hk0 hklt heq => ?_⟩
    · rw [hiter_int _ dp.v hvnbr]; congr 1; apply PhysDart.ext
      · rfl
      · exact (hfan.2.2.2.1 dp.v hvnbr).1
      · dsimp only; rw [(hfan.2.2.2.1 dp.v hvnbr).1]
    · rw [hiter_int k dp.v hvnbr] at heq
      exact (hfan.2.2.2.1 dp.v hvnbr).2 k hk0 hklt (congrArg PhysDart.v (GluedDart.phys.inj heq))
  · intro d₁ d₂ h1 h2
    obtain ⟨dp₁, rfl, hu1, hv1⟩ := hchart d₁ h1
    obtain ⟨dp₂, rfl, hu2, hv2⟩ := hchart d₂ h2
    have hdp1 : dp₁ = ⟨v, dp₁.v, nextNbr P v dp₁.v,
        (Finset.mem_filter.mp (hfan.2.2.1 dp₁.v hv1).2.2.2.1).1, (hfan.2.2.1 dp₁.v hv1).2.2.2.2⟩ := by
      apply PhysDart.ext; exact hu1; rfl; exact (hu1 ▸ dp₁.nextNbr_eq).symm
    have hdp2 : dp₂ = ⟨v, dp₂.v, nextNbr P v dp₂.v,
        (Finset.mem_filter.mp (hfan.2.2.1 dp₂.v hv2).2.2.2.1).1, (hfan.2.2.1 dp₂.v hv2).2.2.2.2⟩ := by
      apply PhysDart.ext; exact hu2; rfl; exact (hu2 ▸ dp₂.nextNbr_eq).symm
    have horb_all : Finset.univ.image (fun j : Fin (nbrs P v).card => (nextNbr P v)^[j.val] dp₁.v) = nbrs P v := by
      have hsub : Finset.univ.image (fun j : Fin (nbrs P v).card => (nextNbr P v)^[j.val] dp₁.v) ⊆ nbrs P v := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        have hmem : ∀ m : ℕ, (nextNbr P v)^[m] dp₁.v ∈ nbrs P v := fun m => by
          induction m with | zero => exact hv1 | succ m ih => rw [Function.iterate_succ_apply']; exact (hfan.2.2.1 _ ih).1
        exact hmem j.val
      have hinj : Function.Injective (fun j : Fin (nbrs P v).card => (nextNbr P v)^[j.val] dp₁.v) := fun a b hab =>
        Fin.ext (cycle_orbit_inj (nextNbr P v) dp₁.v (nbrs P v).card
          (hfan.2.2.2.1 dp₁.v hv1).1 (hfan.2.2.2.1 dp₁.v hv1).2 a.isLt b.isLt hab)
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
    have hmem2 : dp₂.v ∈ Finset.univ.image (fun j : Fin (nbrs P v).card => (nextNbr P v)^[j.val] dp₁.v) := by
      rw [horb_all]; exact hv2
    rcases Finset.mem_image.mp hmem2 with ⟨j, _, hj⟩
    refine ⟨j.val, j.isLt, ?_⟩
    rw [hdp1, hdp2, hiter_int j.val dp₁.v hv1]; congr 1; apply PhysDart.ext
    · rfl
    · exact hj
    · dsimp only; rw [hj]

/-- Complete CCW `rotV` orbit theorem at every vertex `v : GluedVert C`. -/
theorem glued_rotV_orbit {C : ContainerData} (P : PhysicalComplex C) (v : GluedVert C) :
    1 ≤ gluedDeg P v ∧ 4 ≤ gluedDeg P v ∧
    (∃ d : GluedDart C P, (gluedDartTri P).vert d = v) ∧
    (∀ d : GluedDart C P, (gluedDartTri P).vert d = v →
      (gluedDartTri P).rotV^[gluedDeg P v] d = d ∧
      (∀ k, 0 < k → k < gluedDeg P v → (gluedDartTri P).rotV^[k] d ≠ d)) ∧
    (∀ d₁ d₂ : GluedDart C P, (gluedDartTri P).vert d₁ = v → (gluedDartTri P).vert d₂ = v →
      ∃ k < gluedDeg P v, (gluedDartTri P).rotV^[k] d₁ = d₂) := by
  cases v with
  | ext p hp => exact glued_rotV_orbit_ext P p hp
  | phys v hv =>
    by_cases hQ : v ∈ C.Q.toFinset
    · obtain ⟨i_nat, hi_lt, hv_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hQ)
      subst hv_eq
      exact glued_rotV_orbit_bdry P ⟨i_nat, hi_lt⟩ hv
    · exact glued_rotV_orbit_int P v hv hQ

end Conjectures.ArxivProblems.TriangularMinusOneAux
