import Conjectures.ArxivProblems.TriangularMinusOne.GluedPlaneCore
import Conjectures.ArxivProblems.TriangularMinusOne.WeightedAngle

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.3 (Part 2b: gluedPlaneTri, deg >= 4, simplicity, wall three sectors, and
Lemma 3.1 glued_weight_ineq) of the Erdos-Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

noncomputable def gluedPlaneTri {C : ContainerData} (P : PhysicalComplex C) :
    PlaneTri (GluedDart C P) (GluedVert C) where
  T := gluedDartTri P
  deg := gluedDeg P
  deg_pos := fun v => (glued_rotV_orbit P v).1
  exists_dart := fun v => (glued_rotV_orbit P v).2.2.1
  rotV_pow_deg := fun d => ((glued_rotV_orbit P ((gluedDartTri P).vert d)).2.2.2.1 d rfl).1
  rotV_inj_lt := fun d k hk0 hklt => ((glued_rotV_orbit P ((gluedDartTri P).vert d)).2.2.2.1 d rfl).2 k hk0 hklt
  rotV_trans := fun d₁ d₂ hv => (glued_rotV_orbit P ((gluedDartTri P).vert d₁)).2.2.2.2 d₁ d₂ rfl hv.symm
  suppV := gluedPhysV C
  deg_eq_six_of_notMem := fun v hv => by
    cases v with
    | phys p hp => exact absurd ((mem_gluedPhysV_iff C _).mpr ⟨p, hp, rfl⟩) hv
    | ext p hp => rfl
  sum_defc_zero := by
    have hQnod : C.Q.Nodup := C.hstar.nodup
    -- Compute `∑ v ∈ gluedPhysV C, ((gluedDeg P v : ℤ) - 6)` via `ℝ` cast and `physical_disk_euler`:
    suffices hR : (∑ v ∈ gluedPhysV C, ((gluedDeg P v : ℝ) - 6)) = 0 by
      have hcast : ((∑ v ∈ gluedPhysV C, ((gluedDeg P v : ℤ) - 6) : ℤ) : ℝ) = 0 := by
        push_cast; exact hR
      exact_mod_cast hcast
    unfold gluedPhysV
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (GluedVert.phys.inj h))]
    have hattach : ∑ x ∈ C.V.attach, ((gluedDeg P (.phys x.1 x.2) : ℝ) - 6) =
        ∑ v ∈ C.V, if h : v ∈ C.V then ((gluedDeg P (.phys v h) : ℝ) - 6) else 0 := by
      rw [← Finset.sum_attach C.V]; refine Finset.sum_congr rfl fun x _ => by simp [x.2]
    rw [hattach]
    have hsplit := Finset.sum_sdiff C.hQ_sub (f := fun v => if h : v ∈ C.V then ((gluedDeg P (.phys v h) : ℝ) - 6) else 0)
    have hint : ∑ v ∈ C.V \ C.Q.toFinset, (if h : v ∈ C.V then ((gluedDeg P (.phys v h) : ℝ) - 6) else 0) =
        ∑ v ∈ C.V \ C.Q.toFinset, (((facesAt P v).card : ℝ) - 6) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv1 := (Finset.mem_sdiff.mp hv).1
      have hv2 := (Finset.mem_sdiff.mp hv).2
      rw [dite_eq_left_of_eq_true (eq_true hv1), gluedDeg_int P hv1 hv2,
          ← (interior_vertex_fan P hv1 hv2).2.1]
    have hbdry : ∑ v ∈ C.Q.toFinset, (if h : v ∈ C.V then ((gluedDeg P (.phys v h) : ℝ) - 6) else 0) =
        ∑ v ∈ C.Q.toFinset, ((facesAt P v).card : ℝ) - ∑ i : Fin C.Q.length, (refT C i : ℝ) := by
      have himg : C.Q.toFinset = Finset.univ.image (fun i : Fin C.Q.length => C.Q[i]) := by
        ext x; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, List.mem_iff_getElem]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i.val, i.isLt, h⟩⟩
      rw [himg, Finset.sum_image (g := fun i : Fin C.Q.length => C.Q[i])
          (fun i _ j _ h => Fin.ext ((List.Nodup.getElem_inj_iff hQnod).mp h)),
          Finset.sum_image (g := fun i : Fin C.Q.length => C.Q[i])
          (fun i _ j _ h => Fin.ext ((List.Nodup.getElem_inj_iff hQnod).mp h)),
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hvi : C.Q[i] ∈ C.V := C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))
      rw [dite_eq_left_of_eq_true (eq_true hvi), gluedDeg_bdry P i]
      have ht : refT C i ≤ 6 := by unfold refT; split_ifs <;> omega
      rw [Nat.cast_add, Nat.cast_sub ht]; ring
    -- Double-count `∑ v ∈ C.V, (facesAt P v).card = 3 * P.K.faces.card`:
    have h3F : ∑ v ∈ C.V, ((facesAt P v).card : ℝ) = 3 * (P.K.faces.card : ℝ) := by
      have hnat : ∑ v ∈ C.V, (facesAt P v).card = 3 * P.K.faces.card := by
        calc ∑ v ∈ C.V, (facesAt P v).card
            = ∑ v ∈ C.V, ∑ f ∈ P.K.faces, if v ∈ f then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => by unfold facesAt; rw [Finset.card_filter]
          _ = ∑ f ∈ P.K.faces, ∑ v ∈ C.V, if v ∈ f then 1 else 0 := Finset.sum_comm
          _ = ∑ f ∈ P.K.faces, 3 := by
              refine Finset.sum_congr rfl fun f hf => ?_
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (P.K.faces_sub f hf), P.K.faces_card f hf]
          _ = 3 * P.K.faces.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    have hsplitF := Finset.sum_sdiff C.hQ_sub (f := fun v => ((facesAt P v).card : ℝ))
    have hcard_int : ((C.V \ C.Q.toFinset).card : ℝ) = (C.V.card : ℝ) - (C.Q.length : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr C.hQ_sub, List.toFinset_card_of_nodup hQnod]
      have hle : C.Q.length ≤ C.V.card := by rw [← List.toFinset_card_of_nodup hQnod]; exact Finset.card_le_card C.hQ_sub
      exact Nat.cast_sub hle
    rw [← hsplit, hint, hbdry, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard_int, sum_refT_eq C]
    linarith [hsplitF, h3F, physical_disk_euler P]

/-! ### Part 3: Minimum degree `≥ 4`, `no_loop`, `no_parallel`, and `wall_three_sectors` -/

lemma glued_deg_ge_four {C : ContainerData} (P : PhysicalComplex C) (v : GluedVert C) :
    4 ≤ (gluedPlaneTri P).deg v := (glued_rotV_orbit P v).2.1

lemma glued_no_loop {C : ContainerData} (P : PhysicalComplex C) (d : GluedDart C P) :
    (gluedPlaneTri P).T.vert d ≠ (gluedPlaneTri P).T.head d := by
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  cases d with
  | phys dp =>
    change GluedVert.phys dp.u _ ≠ (gluedDartTri P).vert ((gluedDartTri P).twin (.phys dp))
    rw [← (gluedDartTri P).vert_nextF (.phys dp)]
    exact fun h => dp.ne_uv (GluedVert.phys.inj h)
  | ext fr hfr =>
    change eisToVert C fr.1 ≠ (gluedDartTri P).vert ((gluedDartTri P).twin (.ext fr hfr))
    rw [← (gluedDartTri P).vert_nextF (.ext fr hfr)]
    change eisToVert C fr.1 ≠ eisToVert C (stepNextF fr).1
    have hne : fr.1 ≠ (stepNextF fr).1 := by
      rcases fr with ⟨p, d⟩
      intro h; have h0 : unitVec d = (0, 0) := by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        unfold stepNextF eAdd at h1 h2; dsimp only at h1 h2; ext <;> dsimp only <;> omega
      fin_cases d <;> simp [unitVec, rotEis] at h0
    have hnf2 : inRefFace C.isRhom C.k (stepNextF fr) = false := by rw [inRefFace_stepNextF]; exact hfr
    rcases inRefFace_false_vert_fin C hfr with h1 | ⟨i1, hi1⟩ <;>
      rcases inRefFace_false_vert_fin C hnf2 with h2 | ⟨i2, hi2⟩
    · rw [eisToVert_ext C h1, eisToVert_ext C h2]; intro h; exact hne (GluedVert.ext.inj h)
    · rw [eisToVert_ext C h1, hi2, eisToVert_bdry C i2]; intro h; cases h
    · rw [hi1, eisToVert_bdry C i1, eisToVert_ext C h2]; intro h; cases h
    · rw [hi1, eisToVert_bdry C i1, hi2, eisToVert_bdry C i2]
      intro h
      have hij : i1 = i2 := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp (GluedVert.phys.inj h))
      exact hne (hi1.trans (by rw [hij]; exact hi2.symm))

/-- Helper: in `Ω_ref(isRhom, k)` (`k ≥ 2`), an exterior lattice dart (`inRefFace = false`) whose
tail AND head both lie in `Ω_ref` MUST be an exterior boundary dart `extBdryDart i`! -/
lemma ext_dart_both_inRef_eq_extBdry (isRhom : Bool) {k : ℕ} (hk : 2 ≤ k) {fr : DevFrame}
    (hfr : inRefFace isRhom k fr = false)
    (h1 : inRefVert isRhom k fr.1 = true)
    (h2 : inRefVert isRhom k (stepNextF fr).1 = true) :
    ∃ i : Fin (refBdryLen isRhom k), fr = extBdryDart isRhom k i.val := by
  -- Show `inRefFace isRhom k (stepTwin fr) = true`, then apply `inRefFace_extBdry_iff`!
  refine (inRefFace_extBdry_iff isRhom (by omega) fr).mp ⟨hfr, ?_⟩
  rcases fr with ⟨⟨a, b⟩, d⟩
  unfold inRefFace at hfr ⊢
  rw [stepNextF_one, stepNextF_two] at hfr
  rw [stepNextF_one] at h2
  have htw1 : (stepTwin ((a, b), d)).1 = eAdd (a, b) (unitVec d) := rfl
  have htw2 : (stepNextF (stepTwin ((a, b), d))).1 = (a, b) := by
    unfold stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
  have htw3 := stepTwin_nextF_two ((a, b), d)
  rw [htw1, htw2, htw3]
  have h3 : inRefVert isRhom k (eAdd (a, b) (unitVec (d + 1))) = false := by
    cases h : inRefVert isRhom k (eAdd (a, b) (unitVec (d + 1)))
    · rfl
    · simp [h1, h2, h] at hfr
  have h4 : inRefVert isRhom k (eAdd (a, b) (unitVec (d + 5))) = true := by
    cases isRhom
    · unfold inRefVert at h1 h2 h3 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 h2 h3 ⊢
      fin_cases d <;> simp [eAdd, unitVec, rotEis] at h1 h2 h3 ⊢ <;> omega
    · unfold inRefVert at h1 h2 h3 ⊢
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 h2 h3 ⊢
      fin_cases d <;> simp [eAdd, unitVec, rotEis] at h1 h2 h3 ⊢ <;> omega
  simp [h1, h2, h4]

lemma glued_no_parallel {C : ContainerData} (P : PhysicalComplex C) (d₁ d₂ : GluedDart C P)
    (hv : (gluedPlaneTri P).T.vert d₁ = (gluedPlaneTri P).T.vert d₂)
    (hh : (gluedPlaneTri P).T.head d₁ = (gluedPlaneTri P).T.head d₂) : d₁ = d₂ := by
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  have hk2 : 2 ≤ C.k := by have := C.hk; omega
  have hhead_eq : ∀ d : GluedDart C P, (gluedPlaneTri P).T.head d = (gluedDartTri P).vert ((gluedDartTri P).nextF d) :=
    fun d => ((gluedDartTri P).vert_nextF d).symm
  rw [hhead_eq, hhead_eq] at hh
  have heis_inj : ∀ {p q : Eis},
      (inRefVert C.isRhom C.k p = false ∨ ∃ i : Fin C.Q.length, p = bdryEis C.isRhom C.k i.val) →
      (inRefVert C.isRhom C.k q = false ∨ ∃ i : Fin C.Q.length, q = bdryEis C.isRhom C.k i.val) →
      eisToVert C p = eisToVert C q → p = q := by
    intro p q hp hq heq
    rcases hp with h1 | ⟨i1, rfl⟩ <;> rcases hq with h2 | ⟨i2, rfl⟩
    · rw [eisToVert_ext C h1, eisToVert_ext C h2] at heq; exact GluedVert.ext.inj heq
    · rw [eisToVert_ext C h1, eisToVert_bdry C i2] at heq; cases heq
    · rw [eisToVert_bdry C i1, eisToVert_ext C h2] at heq; cases heq
    · rw [eisToVert_bdry C i1, eisToVert_bdry C i2] at heq
      have hij : i1 = i2 := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp (GluedVert.phys.inj heq))
      rw [hij]
  cases d₁ with
  | phys dp₁ =>
    cases d₂ with
    | phys dp₂ =>
      have hu : dp₁.u = dp₂.u := GluedVert.phys.inj hv
      have hvv : dp₁.v = dp₂.v := GluedVert.phys.inj hh
      congr 1; apply PhysDart.ext
      · exact hu
      · exact hvv
      · have h1 := dp₁.nextNbr_eq; rw [hu, hvv] at h1; exact h1.symm.trans dp₂.nextNbr_eq
    | ext fr hfr =>
      exfalso
      -- Both tail and head of `fr` map to physical vertices, hence lie on `∂Ω_ref`!
      have hnf2 : inRefFace C.isRhom C.k (stepNextF fr) = false := by rw [inRefFace_stepNextF]; exact hfr
      have h1 : inRefVert C.isRhom C.k fr.1 = true := by
        rcases inRefFace_false_vert_fin C hfr with hf | ⟨i, hi⟩
        · change GluedVert.phys dp₁.u _ = eisToVert C fr.1 at hv
          rw [eisToVert_ext C hf] at hv; cases hv
        · rw [hi]; exact bdryEis_inRefVert C.isRhom hk1 (by rw [← qLen_eq_refBdryLen C]; exact i.isLt)
      have h2 : inRefVert C.isRhom C.k (stepNextF fr).1 = true := by
        rcases inRefFace_false_vert_fin C hnf2 with hf | ⟨i, hi⟩
        · change GluedVert.phys dp₁.v _ = eisToVert C (stepNextF fr).1 at hh
          rw [eisToVert_ext C hf] at hh; cases hh
        · rw [hi]; exact bdryEis_inRefVert C.isRhom hk1 (by rw [← qLen_eq_refBdryLen C]; exact i.isLt)
      obtain ⟨i, rfl⟩ := ext_dart_both_inRef_eq_extBdry C.isRhom hk2 hfr h1 h2
      have hi' : i.val < C.Q.length := by rw [qLen_eq_refBdryLen C]; exact i.isLt
      set iF : Fin C.Q.length := ⟨i.val, hi'⟩
      have hfr1 : (extBdryDart C.isRhom C.k i.val).1 = bdryEis C.isRhom C.k (nextFin iF).val := by
        unfold extBdryDart stepTwin; dsimp only
        rw [bdryEis_step C.isRhom hk1 i.isLt]; congr 1; unfold nextFin; dsimp only
        exact congrArg (fun n => (i.val + 1) % n) (qLen_eq_refBdryLen C).symm
      have hfr2 : (stepNextF (extBdryDart C.isRhom C.k i.val)).1 = bdryEis C.isRhom C.k iF.val := by
        unfold extBdryDart stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
      change GluedVert.phys dp₁.u _ = eisToVert C _ at hv
      change GluedVert.phys dp₁.v _ = eisToVert C _ at hh
      rw [hfr1, eisToVert_bdry C (nextFin iF)] at hv
      rw [hfr2, eisToVert_bdry C iF] at hh
      have hu : dp₁.u = C.Q[nextFin iF] := GluedVert.phys.inj hv
      have hvv : dp₁.v = C.Q[iF] := GluedVert.phys.inj hh
      have hface : ({C.Q[iF], C.Q[nextFin iF], dp₁.w} : Finset Pt) ∈ P.K.faces := by
        convert dp₁.hface using 1; rw [hu, hvv]; ext x; simp; tauto
      have hpos := P.hbdry_face_ccw iF dp₁.w hface
      have hccw := dp₁.hccw; rw [hu, hvv] at hccw
      unfold cross2 at hpos hccw; linarith
  | ext fr₁ hfr₁ =>
    cases d₂ with
    | phys dp₂ =>
      -- Symmetric to above!
      exfalso
      have hnf1 : inRefFace C.isRhom C.k (stepNextF fr₁) = false := by rw [inRefFace_stepNextF]; exact hfr₁
      have h1 : inRefVert C.isRhom C.k fr₁.1 = true := by
        rcases inRefFace_false_vert_fin C hfr₁ with hf | ⟨i, hi⟩
        · change eisToVert C fr₁.1 = GluedVert.phys dp₂.u _ at hv
          rw [eisToVert_ext C hf] at hv; cases hv
        · rw [hi]; exact bdryEis_inRefVert C.isRhom hk1 (by rw [← qLen_eq_refBdryLen C]; exact i.isLt)
      have h2 : inRefVert C.isRhom C.k (stepNextF fr₁).1 = true := by
        rcases inRefFace_false_vert_fin C hnf1 with hf | ⟨i, hi⟩
        · change eisToVert C (stepNextF fr₁).1 = GluedVert.phys dp₂.v _ at hh
          rw [eisToVert_ext C hf] at hh; cases hh
        · rw [hi]; exact bdryEis_inRefVert C.isRhom hk1 (by rw [← qLen_eq_refBdryLen C]; exact i.isLt)
      obtain ⟨i, rfl⟩ := ext_dart_both_inRef_eq_extBdry C.isRhom hk2 hfr₁ h1 h2
      have hi' : i.val < C.Q.length := by rw [qLen_eq_refBdryLen C]; exact i.isLt
      set iF : Fin C.Q.length := ⟨i.val, hi'⟩
      have hfr1' : (extBdryDart C.isRhom C.k i.val).1 = bdryEis C.isRhom C.k (nextFin iF).val := by
        unfold extBdryDart stepTwin; dsimp only
        rw [bdryEis_step C.isRhom hk1 i.isLt]; congr 1; unfold nextFin; dsimp only
        exact congrArg (fun n => (i.val + 1) % n) (qLen_eq_refBdryLen C).symm
      have hfr2' : (stepNextF (extBdryDart C.isRhom C.k i.val)).1 = bdryEis C.isRhom C.k iF.val := by
        unfold extBdryDart stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
      change eisToVert C _ = GluedVert.phys dp₂.u _ at hv
      change eisToVert C _ = GluedVert.phys dp₂.v _ at hh
      rw [hfr1', eisToVert_bdry C (nextFin iF)] at hv
      rw [hfr2', eisToVert_bdry C iF] at hh
      have hu : dp₂.u = C.Q[nextFin iF] := (GluedVert.phys.inj hv).symm
      have hvv : dp₂.v = C.Q[iF] := (GluedVert.phys.inj hh).symm
      have hface : ({C.Q[iF], C.Q[nextFin iF], dp₂.w} : Finset Pt) ∈ P.K.faces := by
        convert dp₂.hface using 1; rw [hu, hvv]; ext x; simp; tauto
      have hpos := P.hbdry_face_ccw iF dp₂.w hface
      have hccw := dp₂.hccw; rw [hu, hvv] at hccw
      unfold cross2 at hpos hccw; linarith
    | ext fr₂ hfr₂ =>
      have hp : fr₁.1 = fr₂.1 := heis_inj (inRefFace_false_vert_fin C hfr₁) (inRefFace_false_vert_fin C hfr₂) hv
      have hq : (stepNextF fr₁).1 = (stepNextF fr₂).1 :=
        heis_inj (inRefFace_false_vert_fin C (by rw [inRefFace_stepNextF]; exact hfr₁))
          (inRefFace_false_vert_fin C (by rw [inRefFace_stepNextF]; exact hfr₂)) hh
      have hdir : fr₁.2 = fr₂.2 := by
        rcases fr₁ with ⟨p₁, d₁⟩; rcases fr₂ with ⟨p₂, d₂⟩
        dsimp only at hp ⊢
        rw [stepNextF_one, stepNextF_one, hp] at hq
        have huv : unitVec d₁ = unitVec d₂ := by
          have h1 := congrArg Prod.fst hq; have h2 := congrArg Prod.snd hq
          unfold eAdd at h1 h2; dsimp only at h1 h2
          exact Prod.ext (by omega) (by omega)
        fin_cases d₁ <;> fin_cases d₂ <;> simp [unitVec, rotEis] at huv ⊢
      have hfeq : fr₁ = fr₂ := Prod.ext hp hdir
      simp only [hfeq]

/-- Noncorner wall vertex finset `wallV ⊆ gluedPhysV C` and wall neighbor maps `wNext`, `wPrev`. -/
noncomputable def gluedWallV (C : ContainerData) : Finset (GluedVert C) :=
  (Finset.univ.filter (fun i : Fin C.Q.length => i.val % C.k ≠ 0)).image
    (fun i : Fin C.Q.length => GluedVert.phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))))

noncomputable def gluedWNext (C : ContainerData) (v : GluedVert C) : GluedVert C :=
  if h : ∃ i : Fin C.Q.length, v = .phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))) then
    .phys C.Q[nextFin h.choose] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (nextFin h.choose).isLt)))
  else v

noncomputable def gluedWPrev (C : ContainerData) (v : GluedVert C) : GluedVert C :=
  if h : ∃ i : Fin C.Q.length, v = .phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))) then
    .phys C.Q[prevFin h.choose] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (prevFin h.choose).isLt)))
  else v

lemma gluedWNext_bdry (C : ContainerData) (i : Fin C.Q.length) :
    gluedWNext C (.phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt)))) =
      .phys C.Q[nextFin i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (nextFin i).isLt))) := by
  have hex : ∃ j : Fin C.Q.length,
      (GluedVert.phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))) : GluedVert C) =
      .phys C.Q[j] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem j.isLt))) := ⟨i, rfl⟩
  unfold gluedWNext; rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hij : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp (GluedVert.phys.inj hex.choose_spec.symm))
  simp only [hij]

lemma gluedWPrev_bdry (C : ContainerData) (i : Fin C.Q.length) :
    gluedWPrev C (.phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt)))) =
      .phys C.Q[prevFin i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (prevFin i).isLt))) := by
  have hex : ∃ j : Fin C.Q.length,
      (GluedVert.phys C.Q[i] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))) : GluedVert C) =
      .phys C.Q[j] (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem j.isLt))) := ⟨i, rfl⟩
  unfold gluedWPrev; rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hij : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp (GluedVert.phys.inj hex.choose_spec.symm))
  simp only [hij]

/-- `wall_three_sectors` for `PhysPlane`: every noncorner wall vertex has 3 exterior sectors
separating `wPrev v` from `wNext v`, whose 2 intermediate rays land outside `gluedPhysV C`. -/
theorem glued_wall_three_sectors {C : ContainerData} (P : PhysicalComplex C) :
    ∀ v ∈ gluedWallV C, ∃ d : GluedDart C P,
      (gluedPlaneTri P).T.vert d = v ∧
      (gluedPlaneTri P).T.head d = gluedWPrev C v ∧
      (gluedPlaneTri P).T.head ((gluedPlaneTri P).T.rotV^[3] d) = gluedWNext C v ∧
      (gluedPlaneTri P).T.head ((gluedPlaneTri P).T.rotV d) ∉ gluedPhysV C ∧
      (gluedPlaneTri P).T.head ((gluedPlaneTri P).T.rotV^[2] d) ∉ gluedPhysV C := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
  have hmod : i.val % C.k ≠ 0 := (Finset.mem_filter.mp hi).2
  have hk1 : 1 ≤ C.k := by have := C.hk; omega
  have hk2 : 2 ≤ C.k := by have := C.hk; omega
  have hi_eis : i.val < refBdryLen C.isRhom C.k := by rw [← qLen_eq_refBdryLen C]; exact i.isLt
  have hprev_eq : (prevFin i).val = (i.val + refBdryLen C.isRhom C.k - 1) % refBdryLen C.isRhom C.k := by
    unfold prevFin; dsimp only; exact congrArg (fun n => (i.val + n - 1) % n) (qLen_eq_refBdryLen C)
  have hsec := ext_sector_at_bdry C.isRhom hk2 ⟨i.val, hi_eis⟩
  have ht3 : refTIdx C.isRhom C.k i.val = 3 := by unfold refTIdx; split_ifs; omega
  set dStart : Fin 6 := bdryDir C.isRhom C.k (prevFin i).val + 3
  have hdStart_eq : dStart = bdryDir C.isRhom C.k ((i.val + refBdryLen C.isRhom C.k - 1) % refBdryLen C.isRhom C.k) + 3 := by
    dsimp only [dStart]; rw [hprev_eq]
  have hnf : ∀ s < 3, inRefFace C.isRhom C.k (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 s) = false := fun s hs => by
    rw [hdStart_eq]; exact hsec.2.1 s (by rw [ht3]; omega)
  have hout_vert : ∀ s, 0 < s → s < 3 →
      inRefVert C.isRhom C.k (eAdd (bdryEis C.isRhom C.k i.val) (unitVec (dStart + Fin.ofNat 6 s))) = false := fun s h1 h2 => by
    rw [hdStart_eq]; exact hsec.2.2.1 s h1 (by rw [ht3]; omega)
  set d0 : GluedDart C P := .ext (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 0) (hnf 0 (by omega))
  set d1 : GluedDart C P := .ext (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 1) (hnf 1 (by omega))
  set d2 : GluedDart C P := .ext (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 2) (hnf 2 (by omega))
  have hrot01 : (gluedDartTri P).rotV d0 = d1 := by
    unfold DartTri.rotV DartTri.prevF; dsimp only [d0, d1]
    have hnf_pf : inRefFace C.isRhom C.k (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 0))) = false := by
      rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hnf 0 (by omega)
    change gluedTwin P (.ext (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 0))) hnf_pf) = _
    have htw : stepTwin (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 0))) =
        (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 1) := by
      refine (stepRotV_eq _).trans ?_; congr 1; dsimp only; generalize dStart = dd; fin_cases dd <;> decide
    have htw_f : inRefFace C.isRhom C.k (stepTwin (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 0)))) = false := by
      rw [htw]; exact hnf 1 (by omega)
    rw [gluedTwin_ext_int P hnf_pf htw_f]; simp only [htw]
  have hrot12 : (gluedDartTri P).rotV d1 = d2 := by
    unfold DartTri.rotV DartTri.prevF; dsimp only [d1, d2]
    have hnf_pf : inRefFace C.isRhom C.k (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 1))) = false := by
      rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hnf 1 (by omega)
    change gluedTwin P (.ext (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 1))) hnf_pf) = _
    have htw : stepTwin (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 1))) =
        (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 2) := by
      refine (stepRotV_eq _).trans ?_; congr 1; dsimp only; generalize dStart = dd; fin_cases dd <;> decide
    have htw_f : inRefFace C.isRhom C.k (stepTwin (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 1)))) = false := by
      rw [htw]; exact hnf 2 (by omega)
    rw [gluedTwin_ext_int P hnf_pf htw_f]; simp only [htw]
  have hrot23 : (gluedDartTri P).rotV d2 = .phys (bdryPhysDart P i) := by
    unfold DartTri.rotV DartTri.prevF; dsimp only [d2]
    have hnf_pf : inRefFace C.isRhom C.k (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 2))) = false := by
      rw [inRefFace_stepNextF, inRefFace_stepNextF]; exact hnf 2 (by omega)
    change gluedTwin P (.ext (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 2))) hnf_pf) = _
    have hpf : stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 2)) =
        extBdryDart C.isRhom C.k i.val := by
      apply (Function.LeftInverse.injective stepTwin_invol)
      refine (stepRotV_eq _).trans ?_
      unfold extBdryDart; rw [stepTwin_invol]
      congr 1; dsimp only; rw [hsec.1, ← hdStart_eq, ht3]
      generalize dStart = dd; fin_cases dd <;> decide
    have hnf_b : inRefFace C.isRhom C.k (extBdryDart C.isRhom C.k i.val) = false := by
      rw [← hpf]; exact hnf_pf
    have hdeq : (GluedDart.ext (stepNextF (stepNextF (bdryEis C.isRhom C.k i.val, dStart + Fin.ofNat 6 2))) hnf_pf : GluedDart C P) =
        .ext (extBdryDart C.isRhom C.k i.val) hnf_b := by simp only [hpf]
    rw [hdeq]; exact gluedTwin_ext_bdry P i hnf_b
  have hhead_eq : ∀ d : GluedDart C P, (gluedDartTri P).head d = (gluedDartTri P).vert ((gluedDartTri P).nextF d) :=
    fun d => ((gluedDartTri P).vert_nextF d).symm
  refine ⟨d0, eisToVert_bdry C i, ?_, ?_, ?_, ?_⟩
  · -- head d0 = wPrev v:
    change (gluedDartTri P).head d0 = gluedWPrev C _
    rw [gluedWPrev_bdry, hhead_eq]; dsimp only [d0]
    change eisToVert C (eAdd (bdryEis C.isRhom C.k i.val) (unitVec (dStart + Fin.ofNat 6 0))) = _
    have hprev_next : nextFin (prevFin i) = i := by
      have hQ3 := C.hstar.len_ge
      ext; dsimp only [nextFin, prevFin]
      by_cases h0 : i.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length),
            show C.Q.length - 1 + 1 = C.Q.length by omega, Nat.mod_self]
      · rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.Q.length),
            show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    have hstep : eAdd (bdryEis C.isRhom C.k (prevFin i).val) (unitVec (bdryDir C.isRhom C.k (prevFin i).val)) =
        bdryEis C.isRhom C.k i.val := by
      rw [bdryEis_step C.isRhom hk1 (by rw [← qLen_eq_refBdryLen C]; exact (prevFin i).isLt)]
      have hnp := congrArg Fin.val hprev_next; unfold nextFin at hnp; dsimp only at hnp
      rw [congrArg (fun n => ((prevFin i).val + 1) % n) (qLen_eq_refBdryLen C).symm, hnp]
    have hback : eAdd (bdryEis C.isRhom C.k i.val) (unitVec (dStart + Fin.ofNat 6 0)) =
        bdryEis C.isRhom C.k (prevFin i).val := by
      rw [← hstep, eAdd_assoc]
      have hd0 : dStart + Fin.ofNat 6 0 = bdryDir C.isRhom C.k (prevFin i).val + 3 := by
        dsimp only [dStart]; generalize bdryDir C.isRhom C.k (prevFin i).val = dd; fin_cases dd <;> decide
      rw [hd0, unitVec_opp, eAdd_zero]
    rw [hback]; exact eisToVert_bdry C (prevFin i)
  · -- head (rotV^[3] d0) = wNext v:
    change (gluedDartTri P).head ((gluedDartTri P).rotV^[3] d0) = gluedWNext C _
    have h3 : (gluedDartTri P).rotV^[3] d0 = .phys (bdryPhysDart P i) := by
      change (gluedDartTri P).rotV ((gluedDartTri P).rotV ((gluedDartTri P).rotV d0)) = _
      rw [hrot01, hrot12, hrot23]
    rw [h3, gluedWNext_bdry, hhead_eq]; rfl
  · -- head (rotV d0) ∉ gluedPhysV C:
    change (gluedDartTri P).head ((gluedDartTri P).rotV d0) ∉ gluedPhysV C
    rw [hrot01, hhead_eq]; dsimp only [d1]
    change eisToVert C (eAdd (bdryEis C.isRhom C.k i.val) (unitVec (dStart + Fin.ofNat 6 1))) ∉ gluedPhysV C
    rw [eisToVert_ext C (hout_vert 1 (by omega) (by omega)), mem_gluedPhysV_iff]
    rintro ⟨_, _, h⟩; cases h
  · -- head (rotV^[2] d0) ∉ gluedPhysV C:
    change (gluedDartTri P).head ((gluedDartTri P).rotV^[2] d0) ∉ gluedPhysV C
    have h2 : (gluedDartTri P).rotV^[2] d0 = d2 := by
      change (gluedDartTri P).rotV ((gluedDartTri P).rotV d0) = d2; rw [hrot01, hrot12]
    rw [h2, hhead_eq]; dsimp only [d2]
    change eisToVert C (eAdd (bdryEis C.isRhom C.k i.val) (unitVec (dStart + Fin.ofNat 6 2))) ∉ gluedPhysV C
    rw [eisToVert_ext C (hout_vert 2 (by omega) (by omega)), mem_gluedPhysV_iff]
    rintro ⟨_, _, h⟩; cases h

/-! ### Part 4: Master weighted angle inequality (Lemma 3.1 `(eq:W3)`) -/

private lemma cross2_cyc1 (x y z : Pt) : cross2 y z x = cross2 x y z := by unfold cross2; ring
private lemma cross2_cyc2 (x y z : Pt) : cross2 z x y = cross2 x y z := by unfold cross2; ring
private lemma cross2_rev1 (x y z : Pt) : cross2 z y x = -cross2 x y z := by unfold cross2; ring
private lemma cross2_rev2 (x y z : Pt) : cross2 x z y = -cross2 x y z := by unfold cross2; ring
private lemma cross2_rev3 (x y z : Pt) : cross2 y x z = -cross2 x y z := by unfold cross2; ring

private lemma triple_zyx {α : Type*} [DecidableEq α] (x y z : α) : ({z, y, x} : Finset α) = {x, y, z} := by
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma triple_xzy {α : Type*} [DecidableEq α] (x y z : α) : ({x, z, y} : Finset α) = {x, y, z} := by
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma triple_yxz {α : Type*} [DecidableEq α] (x y z : α) : ({y, x, z} : Finset α) = {x, y, z} := by
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma triple_yzx {α : Type*} [DecidableEq α] (x y z : α) : ({y, z, x} : Finset α) = {x, y, z} := by
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma triple_zxy {α : Type*} [DecidableEq α] (x y z : α) : ({z, x, y} : Finset α) = {x, y, z} := by
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma glued_wt_face {C : ContainerData} (P : PhysicalComplex C) (a : GluedVert C → ℝ)
    (hface : ∀ d : GluedDart C P, (gluedPlaneTri P).faceExpr a d ≤ 2) :
    let wt : Pt → ℝ := fun p => if h : p ∈ C.V then a (.phys p h) else 0
    ∀ f ∈ P.K.faces, ∀ e ∈ faceEdges f, faceEdgeQ wt f e ≤ 2 := by
  dsimp only
  set wt : Pt → ℝ := fun p => if h : p ∈ C.V then a (.phys p h) else 0
  intro f hf e he
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp (P.K.faces_card f hf)
  have hcr := P.K.faces_nondeg x y z hf hxy hxz hyz
  have hfe := faceEdges_triple hxy hxz hyz
  rw [hfe] at he
  have htri : ∀ p q r : Pt, ({p, q, r} : Finset Pt) = {x, y, z} → 0 < cross2 p q r →
      wt p + wt q - 2 * wt r ≤ 2 := fun p q r hfeq hpos => by
    let dp : PhysDart C P := ⟨p, q, r, hfeq.symm ▸ hf, hpos⟩
    have h1 := hface (.phys dp)
    unfold PlaneTri.faceExpr PlaneTri.oppLeft at h1
    have hv1 : (gluedPlaneTri P).T.vert (.phys dp) = .phys p dp.u_mem := rfl
    have hv2 : (gluedPlaneTri P).T.head (.phys dp) = .phys q dp.v_mem := by
      change (gluedDartTri P).vert ((gluedDartTri P).twin (.phys dp)) = _
      rw [← (gluedDartTri P).vert_nextF (.phys dp)]; rfl
    have hv3 : (gluedPlaneTri P).T.vert ((gluedPlaneTri P).T.prevF (.phys dp)) = .phys r dp.w_mem := rfl
    rw [hv1, hv2, hv3] at h1
    dsimp only [wt]
    rw [dite_eq_left_of_eq_true (eq_true dp.u_mem),
        dite_eq_left_of_eq_true (eq_true dp.v_mem),
        dite_eq_left_of_eq_true (eq_true dp.w_mem)]
    exact h1
  have ⟨hq1, hq2, hq3⟩ := faceEdgeQ_triple wt hxy hxz hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases lt_or_gt_of_ne hcr with hneg | hpos
  · rcases he with rfl | rfl | rfl
    · have h := htri z y x (triple_zyx x y z) (by rw [cross2_rev1]; linarith only [hneg])
      rw [hq1]; linarith only [h]
    · have h := htri x z y (triple_xzy x y z) (by rw [cross2_rev2]; linarith only [hneg])
      rw [hq2]; linarith only [h]
    · have h := htri y x z (triple_yxz x y z) (by rw [cross2_rev3]; linarith only [hneg])
      rw [hq3]; linarith only [h]
  · rcases he with rfl | rfl | rfl
    · have h := htri y z x (triple_yzx x y z) (by rw [cross2_cyc1]; exact hpos)
      rw [hq1]; linarith only [h]
    · have h := htri z x y (triple_zxy x y z) (by rw [cross2_cyc2]; exact hpos)
      rw [hq2]; linarith only [h]
    · have h := htri x y z rfl hpos
      rw [hq3]; linarith only [h]

private lemma glued_wt_edge {C : ContainerData} (P : PhysicalComplex C) (a : GluedVert C → ℝ)
    (F_bad : Finset (GluedDart C P))
    (hedge : ∀ d : GluedDart C P, d ∉ F_bad → (gluedPlaneTri P).edgeExpr a d ≤ 1) :
    let wt : Pt → ℝ := fun p => if h : p ∈ C.V then a (.phys p h) else 0
    let F_bad_int : Finset (GluedDart C P) :=
      F_bad.filter (fun d => match d with | .phys dp => s(dp.u, dp.v) ∉ polyEdgeSet C.Q | .ext _ _ => False)
    let F_bad_e : Finset (Sym2 Pt) :=
      F_bad_int.image (fun d => match d with | .phys dp => s(dp.u, dp.v) | .ext _ _ => s(0, 0))
    ∀ u v c d : Pt, s(u, v) ∈ P.K.edges → s(u, v) ∉ F_bad_e →
      ({u, v, c} : Finset Pt) ∈ P.K.faces → ({u, v, d} : Finset Pt) ∈ P.K.faces →
      ({u, v, c} : Finset Pt) ≠ {u, v, d} → u ≠ v → u ≠ c → v ≠ c → u ≠ d → v ≠ d →
      wt u + wt v - wt c - wt d ≤ 1 := by
  dsimp only
  set wt : Pt → ℝ := fun p => if h : p ∈ C.V then a (.phys p h) else 0
  set F_bad_int : Finset (GluedDart C P) :=
    F_bad.filter (fun d => match d with | .phys dp => s(dp.u, dp.v) ∉ polyEdgeSet C.Q | .ext _ _ => False)
  set F_bad_e : Finset (Sym2 Pt) :=
    F_bad_int.image (fun d => match d with | .phys dp => s(dp.u, dp.v) | .ext _ _ => s(0, 0))
  intro u v c d heK hnb_e hf1 hf2 hf12 huv huc hvc hud hvd
  have hnot_bd : s(u, v) ∉ polyEdgeSet C.Q := by
    intro hbd
    rcases Finset.mem_image.mp hbd with ⟨i, _, hi⟩
    have hinc1 := P.hinc_bdry i; rw [hi] at hinc1
    have hsub : ({({u, v, c} : Finset Pt), {u, v, d}} : Finset (Finset Pt)) ⊆ incFaces P.K s(u, v) := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hf1, fun x hx => by rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
      · exact Finset.mem_filter.mpr ⟨hf2, fun x hx => by rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hf12] at this; unfold edgeInc at hinc1; omega
  have hcr1 := P.K.faces_nondeg u v c hf1 huv huc hvc
  have hcr2 := P.K.faces_nondeg u v d hf2 huv hud hvd
  have hopp : (0 < cross2 u v c ∧ 0 < cross2 v u d) ∨ (0 < cross2 u v d ∧ 0 < cross2 v u c) := by
    rcases lt_or_gt_of_ne hcr1 with hc_neg | hc_pos
    · rcases lt_or_gt_of_ne hcr2 with hd_neg | hd_pos
      · exfalso
        have hc_eq := nextNbr_eq_of_face P ((triple_yxz u v c).symm ▸ hf1) (by rw [cross2_rev3]; linarith only [hc_neg])
        have hd_eq := nextNbr_eq_of_face P ((triple_yxz u v d).symm ▸ hf2) (by rw [cross2_rev3]; linarith only [hd_neg])
        exact hf12 (by rw [hc_eq.symm.trans hd_eq])
      · exact Or.inr ⟨hd_pos, by rw [cross2_rev3]; linarith only [hc_neg]⟩
    · rcases lt_or_gt_of_ne hcr2 with hd_neg | hd_pos
      · exact Or.inl ⟨hc_pos, by rw [cross2_rev3]; linarith only [hd_neg]⟩
      · exfalso
        have hc_eq := nextNbr_eq_of_face P hf1 hc_pos
        have hd_eq := nextNbr_eq_of_face P hf2 hd_pos
        exact hf12 (by rw [hc_eq.symm.trans hd_eq])
  have happly : ∀ c' d' : Pt, ({u, v, c'} : Finset Pt) ∈ P.K.faces → ({u, v, d'} : Finset Pt) ∈ P.K.faces →
      0 < cross2 u v c' → 0 < cross2 v u d' → wt u + wt v - wt c' - wt d' ≤ 1 := fun c' d' hfc hfd hpc hpd => by
    let dp : PhysDart C P := ⟨u, v, c', hfc, hpc⟩
    have hnot_bad : GluedDart.phys dp ∉ F_bad := fun hm =>
      hnb_e (Finset.mem_image.mpr ⟨.phys dp, Finset.mem_filter.mpr ⟨hm, hnot_bd⟩, rfl⟩)
    have he1 := hedge (.phys dp) hnot_bad
    unfold PlaneTri.edgeExpr PlaneTri.oppLeft PlaneTri.oppRight at he1
    obtain ⟨dp', htw, hu', hv'⟩ := gluedTwin_phys_int P dp hnot_bd
    have hdp'_w : dp'.w = d' := by
      have h1 := dp'.nextNbr_eq; rw [hu', hv'] at h1
      exact h1.symm.trans (nextNbr_eq_of_face P ((triple_yxz u v d').symm ▸ hfd) hpd)
    have hv1 : (gluedPlaneTri P).T.vert (.phys dp) = .phys u dp.u_mem := rfl
    have hv2 : (gluedPlaneTri P).T.head (.phys dp) = .phys v dp.v_mem := by
      change (gluedDartTri P).vert ((gluedDartTri P).twin (.phys dp)) = _
      rw [← (gluedDartTri P).vert_nextF (.phys dp)]; rfl
    have hv3 : (gluedPlaneTri P).T.vert ((gluedPlaneTri P).T.prevF (.phys dp)) = .phys c' dp.w_mem := rfl
    have hv4 : (gluedPlaneTri P).T.vert ((gluedPlaneTri P).T.prevF ((gluedPlaneTri P).T.twin (.phys dp))) =
        .phys d' (hdp'_w ▸ dp'.w_mem) := by
      change (gluedDartTri P).vert ((gluedDartTri P).prevF (gluedTwin P (.phys dp))) = _
      rw [htw]; dsimp only [DartTri.prevF, gluedDartTri, PhysDart.nextF]; simp only [hdp'_w]
    rw [hv1, hv2, hv3, hv4] at he1
    dsimp only [wt]
    rw [dite_eq_left_of_eq_true (eq_true dp.u_mem),
        dite_eq_left_of_eq_true (eq_true dp.v_mem),
        dite_eq_left_of_eq_true (eq_true dp.w_mem),
        dite_eq_left_of_eq_true (eq_true (hdp'_w ▸ dp'.w_mem))]
    exact he1
  rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact happly c d hf1 hf2 h1 h2
  · have h := happly d c hf2 hf1 h1 h2; linarith only [h]

private lemma glued_local_del_angle {C : ContainerData} (P : PhysicalComplex C)
    (a b c d : Pt) (hf1 : ({a, b, c} : Finset Pt) ∈ P.K.faces) (hf2 : ({a, b, d} : Finset Pt) ∈ P.K.faces)
    (hne : ({a, b, c} : Finset Pt) ≠ {a, b, d})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    angleDeg a c b + angleDeg a d b ≤ 180 := by
  have heK : s(a, b) ∈ P.K.edges :=
    P.K.faces_edges _ hf1 a (by simp only [Finset.mem_insert, true_or]) b
      (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hab
  have hcr1 := P.K.faces_nondeg a b c hf1 hab hac hbc
  have hcr2 := P.K.faces_nondeg a b d hf2 hab had hbd
  rcases lt_or_gt_of_ne hcr1 with hc_neg | hc_pos
  · rcases lt_or_gt_of_ne hcr2 with hd_neg | hd_pos
    · exfalso
      have hc_eq := nextNbr_eq_of_face P ((triple_yxz a b c).symm ▸ hf1) (by rw [cross2_rev3]; linarith only [hc_neg])
      have hd_eq := nextNbr_eq_of_face P ((triple_yxz a b d).symm ▸ hf2) (by rw [cross2_rev3]; linarith only [hd_neg])
      exact hne (by rw [hc_eq.symm.trans hd_eq])
    · have h := (inCircleDet_nonpos_iff_angle_sum hd_pos hc_neg).mp (P.hlocal_del a b d c heK hf2 hf1 hd_pos hc_neg)
      linarith only [h]
  · rcases lt_or_gt_of_ne hcr2 with hd_neg | hd_pos
    · exact (inCircleDet_nonpos_iff_angle_sum hc_pos hd_neg).mp (P.hlocal_del a b c d heK hf1 hf2 hc_pos hd_neg)
    · exfalso
      have hc_eq := nextNbr_eq_of_face P hf1 hc_pos
      have hd_eq := nextNbr_eq_of_face P hf2 hd_pos
      exact hne (by rw [hc_eq.symm.trans hd_eq])

set_option maxHeartbeats 800000 in
/-- **Lemma 3.1 (`(eq:W3)` + failing-edge bound)** on `gluedPlaneTri P`:
for any vertex weight `a : GluedVert C → ℝ` and twin-closed dart set `F_bad` satisfying
face tests `≤ 2`, edge tests `≤ 1` outside `F_bad`, and wall drop sum `≤ 12 / 5` on `gluedWallV C`,
`60 * σ(a) < 200 + 15 * F_bad.card`. -/
theorem glued_weight_ineq {C : ContainerData} (P : PhysicalComplex C)
    (a : GluedVert C → ℝ) (F_bad : Finset (GluedDart C P))
    (hF_tw : ∀ d ∈ F_bad, (gluedPlaneTri P).T.twin d ∈ F_bad)
    (hface : ∀ d : GluedDart C P, (gluedPlaneTri P).faceExpr a d ≤ 2)
    (hedge : ∀ d : GluedDart C P, d ∉ F_bad → (gluedPlaneTri P).edgeExpr a d ≤ 1)
    (hwall : ∀ v ∈ gluedWallV C,
      max 0 (a v - a (gluedWNext C v)) + max 0 (a v - a (gluedWPrev C v)) ≤ 12 / 5) :
    60 * (gluedPlaneTri P).sigma a < 200 + 15 * (F_bad.card : ℝ) := by
  have hQ3 : 3 ≤ C.Q.length := C.hstar.len_ge
  have hQnod : C.Q.Nodup := C.hstar.nodup
  let wt : Pt → ℝ := fun p => if h : p ∈ C.V then a (.phys p h) else 0
  -- Map interior physical failing darts to undirected failing edges `F_bad_e`:
  let F_bad_int : Finset (GluedDart C P) :=
    F_bad.filter (fun d => match d with
      | .phys dp => s(dp.u, dp.v) ∉ polyEdgeSet C.Q
      | .ext _ _ => False)
  let F_bad_e : Finset (Sym2 Pt) :=
    F_bad_int.image (fun d => match d with
      | .phys dp => s(dp.u, dp.v)
      | .ext _ _ => s(0, 0))
  -- Every `e ∈ F_bad_e` has at least 2 preimages in `F_bad_int` (`d` and `twin d`), so `2 * F_bad_e.card ≤ F_bad.card`:
  have hF_card : 2 * F_bad_e.card ≤ F_bad.card := by
    have hsub : F_bad_int ⊆ F_bad := Finset.filter_subset _ _
    have hfib : ∀ e ∈ F_bad_e, 2 ≤ (F_bad_int.filter (fun d =>
        (match d with | .phys dp => s(dp.u, dp.v) | .ext _ _ => s(0, 0)) = e)).card := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
      cases d with
      | ext _ _ => exact False.elim (Finset.mem_filter.mp hd).2
      | phys dp =>
        have hnb : s(dp.u, dp.v) ∉ polyEdgeSet C.Q := (Finset.mem_filter.mp hd).2
        obtain ⟨dp', htw, hu', hv'⟩ := gluedTwin_phys_int P dp hnb
        have htw_mem : GluedDart.phys dp' ∈ F_bad_int := by
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [← htw]; exact hF_tw (.phys dp) (Finset.mem_filter.mp hd).1
          · dsimp only; rw [hu', hv', Sym2.eq_swap]; exact hnb
        have hne : (GluedDart.phys dp : GluedDart C P) ≠ .phys dp' := fun h => by
          rw [← h] at htw; exact (gluedDartTri P).twin_ne (.phys dp) htw
        have hpair : ({GluedDart.phys dp, GluedDart.phys dp'} : Finset (GluedDart C P)) ⊆
            F_bad_int.filter (fun d => (match d with | .phys x => s(x.u, x.v) | .ext _ _ => s(0, 0)) = s(dp.u, dp.v)) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hd, rfl⟩
          · exact Finset.mem_filter.mpr ⟨htw_mem, by dsimp only; rw [hu', hv', Sym2.eq_swap]⟩
        calc 2 = ({GluedDart.phys dp, GluedDart.phys dp'} : Finset (GluedDart C P)).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hpair
    have hsum := Finset.sum_le_sum hfib
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    have hpart : ∑ e ∈ F_bad_e, (F_bad_int.filter (fun d =>
        (match d with | .phys dp => s(dp.u, dp.v) | .ext _ _ => s(0, 0)) = e)).card = F_bad_int.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hd => ⟨_, Finset.mem_image_of_mem _ hd, hd, rfl⟩⟩
      · intro e1 _ e2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart] at hsum
    exact hsum.trans (Finset.card_le_card hsub)
  -- Apply `weighted_angle_eq_W2_general` on `P.K`:
  have hW2 := weighted_angle_eq_W2_general P.K P.hinc_one_or_two C.hsep
    (fun a b c hf hab hac hbc => by rw [← faceCircumradius_triple hab hac hbc]; exact P.hcircum_lt_one _ hf)
    (glued_local_del_angle P)
    wt (glued_wt_face P a hface) F_bad_e (glued_wt_edge P a F_bad hedge)
  rw [P.hbdry_eq] at hW2
  -- Expand `∑ f ∈ P.K.faces, faceQ wt f` into `60 * sigma a - wall_sum`:
  have hQ_expand : ∑ f ∈ P.K.faces, faceQ wt f =
      60 * (gluedPlaneTri P).sigma a -
        ∑ j : Fin C.Q.length, (wt C.Q[nextFin j] - wt C.Q[j]) * linkIncl C j := by
    have hswap : ∑ f ∈ P.K.faces, faceQ wt f =
        ∑ v ∈ C.V, wt v * (60 * ((facesAt P v).card : ℝ) - ∑ f ∈ facesAt P v, faceAngle f v) := by
      calc ∑ f ∈ P.K.faces, faceQ wt f
          = ∑ f ∈ P.K.faces, ∑ v ∈ C.V, if v ∈ f then wt v * (60 - faceAngle f v) else 0 := by
            refine Finset.sum_congr rfl fun f hf => ?_
            unfold faceQ
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (P.K.faces_sub f hf)]
        _ = ∑ v ∈ C.V, ∑ f ∈ P.K.faces, if v ∈ f then wt v * (60 - faceAngle f v) else 0 := Finset.sum_comm
        _ = ∑ v ∈ C.V, ∑ f ∈ facesAt P v, wt v * (60 - faceAngle f v) := by
            refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
        _ = ∑ v ∈ C.V, wt v * (60 * ((facesAt P v).card : ℝ) - ∑ f ∈ facesAt P v, faceAngle f v) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hsig : 60 * (gluedPlaneTri P).sigma a =
        ∑ v ∈ C.V, if h : v ∈ C.V then wt v * (60 * ((gluedDeg P (.phys v h) : ℝ) - 6)) else 0 := by
      unfold PlaneTri.sigma PlaneTri.defc
      change 60 * ∑ v ∈ gluedPhysV C, a v * (((gluedDeg P v : ℤ) - 6 : ℤ) : ℝ) = _
      rw [Finset.mul_sum]
      unfold gluedPhysV
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext (GluedVert.phys.inj h)), ← Finset.sum_attach C.V]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [wt]; rw [dite_eq_left_of_eq_true (eq_true x.2), dite_eq_left_of_eq_true (eq_true x.2)]
      push_cast; ring
    have hsplit1 := Finset.sum_sdiff C.hQ_sub (f := fun v => wt v * (60 * ((facesAt P v).card : ℝ) - ∑ f ∈ facesAt P v, faceAngle f v))
    have hsplit2 := Finset.sum_sdiff C.hQ_sub (f := fun v => if h : v ∈ C.V then wt v * (60 * ((gluedDeg P (.phys v h) : ℝ) - 6)) else 0)
    have hint_eq : ∑ v ∈ C.V \ C.Q.toFinset, wt v * (60 * ((facesAt P v).card : ℝ) - ∑ f ∈ facesAt P v, faceAngle f v) =
        ∑ v ∈ C.V \ C.Q.toFinset, if h : v ∈ C.V then wt v * (60 * ((gluedDeg P (.phys v h) : ℝ) - 6)) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv1 := (Finset.mem_sdiff.mp hv).1; have hv2 := (Finset.mem_sdiff.mp hv).2
      have hfan := interior_vertex_fan P hv1 hv2
      rw [dite_eq_left_of_eq_true (eq_true hv1), gluedDeg_int P hv1 hv2, hfan.2.1, hfan.2.2.2.2]; ring
    have himg : C.Q.toFinset = Finset.univ.image (fun i : Fin C.Q.length => C.Q[i]) := by
      ext x; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, List.mem_iff_getElem]
      exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i.val, i.isLt, h⟩⟩
    have hbdry_eq : ∑ v ∈ C.Q.toFinset, wt v * (60 * ((facesAt P v).card : ℝ) - ∑ f ∈ facesAt P v, faceAngle f v) =
        (∑ v ∈ C.Q.toFinset, if h : v ∈ C.V then wt v * (60 * ((gluedDeg P (.phys v h) : ℝ) - 6)) else 0) -
        ∑ j : Fin C.Q.length, (wt C.Q[nextFin j] - wt C.Q[j]) * linkIncl C j := by
      rw [himg,
          Finset.sum_image (g := fun i : Fin C.Q.length => C.Q[i])
            (fun i _ j _ h => Fin.ext ((List.Nodup.getElem_inj_iff hQnod).mp h)),
          Finset.sum_image (g := fun i : Fin C.Q.length => C.Q[i])
            (fun i _ j _ h => Fin.ext ((List.Nodup.getElem_inj_iff hQnod).mp h))]
      have hterm : ∀ i : Fin C.Q.length,
          wt C.Q[i] * (60 * ((facesAt P C.Q[i]).card : ℝ) - ∑ f ∈ facesAt P C.Q[i], faceAngle f C.Q[i]) =
          (if h : C.Q[i] ∈ C.V then wt C.Q[i] * (60 * ((gluedDeg P (.phys C.Q[i] h) : ℝ) - 6)) else 0) -
          (wt C.Q[i] * linkIncl C (prevFin i) - wt C.Q[i] * linkIncl C i) := by
        intro i
        have hvi : C.Q[i] ∈ C.V := C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))
        rw [dite_eq_left_of_eq_true (eq_true hvi), gluedDeg_bdry P i, (boundary_vertex_fan P i).2.2.2.2.2.2]
        have ht : refT C i ≤ 6 := by unfold refT; split_ifs <;> omega
        rw [Nat.cast_add, Nat.cast_sub ht]; ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
      congr 1
      have hnext_prev : ∀ j : Fin C.Q.length, prevFin (nextFin j) = j := fun j => by
        ext; dsimp only [nextFin, prevFin]
        by_cases hl : j.val + 1 < C.Q.length
        · rw [Nat.mod_eq_of_lt hl, show j.val + 1 + C.Q.length - 1 = j.val + C.Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · have : j.val + 1 = C.Q.length := by have := j.isLt; omega
          rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length)]; omega
      have hprev_next : ∀ i : Fin C.Q.length, nextFin (prevFin i) = i := fun i => by
        ext; dsimp only [nextFin, prevFin]
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length),
              show C.Q.length - 1 + 1 = C.Q.length by omega, Nat.mod_self]
        · rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.Q.length),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      have hshift : ∑ i : Fin C.Q.length, wt C.Q[i] * linkIncl C (prevFin i) =
          ∑ j : Fin C.Q.length, wt C.Q[nextFin j] * linkIncl C j := by
        refine (Fintype.sum_equiv ⟨nextFin, prevFin, hnext_prev, hprev_next⟩ _ _ fun j => ?_).symm
        change wt C.Q[nextFin j] * linkIncl C j = wt C.Q[nextFin j] * linkIncl C (prevFin (nextFin j))
        rw [hnext_prev j]
      rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap, ← hsplit1, hint_eq, hbdry_eq, hsig, ← hsplit2]; ring
  -- Apply `wall_correction_le` + `wall_144_le_100_Eb`:
  have hnext_prev : ∀ j : Fin C.Q.length, prevFin (nextFin j) = j := fun j => by
    ext; dsimp only [nextFin, prevFin]
    by_cases hl : j.val + 1 < C.Q.length
    · rw [Nat.mod_eq_of_lt hl, show j.val + 1 + C.Q.length - 1 = j.val + C.Q.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have : j.val + 1 = C.Q.length := by have := j.isLt; omega
      rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length)]; omega
  have hprev_next : ∀ i : Fin C.Q.length, nextFin (prevFin i) = i := fun i => by
    ext; dsimp only [nextFin, prevFin]
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length),
          show C.Q.length - 1 + 1 = C.Q.length by omega, Nat.mod_self]
    · rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.Q.length),
          show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have hwc := wall_correction_le (fun i : Fin C.Q.length => wt C.Q[i]) (wallHeight C)
    nextFin prevFin hnext_prev hprev_next (linkIncl C)
    (fun i => (wallHeight_and_linkIncl_props C i).1)
    (fun i => (wallHeight_and_linkIncl_props C i).2.2.2.1)
    (fun i => (wallHeight_and_linkIncl_props C i).2.2.2.2.1)
    (fun i hui => by
      have hmod : i.val % C.k ≠ 0 := fun h0 => hui (wallHeight_corner_zero C i h0)
      have hv_mem : C.Q[i] ∈ C.V := C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))
      have hv_n : C.Q[nextFin i] ∈ C.V := C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (nextFin i).isLt))
      have hv_p : C.Q[prevFin i] ∈ C.V := C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (prevFin i).isLt))
      have hw := hwall (.phys C.Q[i] hv_mem)
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmod⟩, rfl⟩)
      rw [gluedWNext_bdry, gluedWPrev_bdry] at hw
      dsimp only [wt]
      rw [dite_eq_left_of_eq_true (eq_true hv_mem),
          dite_eq_left_of_eq_true (eq_true hv_n),
          dite_eq_left_of_eq_true (eq_true hv_p)]
      exact hw)
  have hHsum : ∑ i : Fin C.Q.length, wallHeight C i = C.Hsum := C.hHsum_eq.symm
  rw [hHsum] at hwc
  have h144 := wall_144_le_100_Eb C.hHsum_nn C.hEb_ge_Hsum
  have hbud := physical_disk_budget P
  have hFc_r : (2 : ℝ) * (F_bad_e.card : ℝ) ≤ (F_bad.card : ℝ) := by exact_mod_cast hF_card
  linarith only [hW2, hQ_expand, hwc, h144, hbud, hFc_r, C.hE0_lt2]

end Conjectures.ArxivProblems.TriangularMinusOneAux
