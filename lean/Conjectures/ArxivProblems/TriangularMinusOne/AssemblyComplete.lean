import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeB
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoProp
import Conjectures.ArxivProblems.TriangularMinusOne.QuadArea

/-! ### AssemblyBudget -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}

def wt (a : GluedVert C → ℝ) (p : Pt) := if h : p ∈ C.V then a (.phys p h) else 0

def Wall (a : GluedVert C → ℝ) : Prop :=
  ∀ v ∈ gluedWallV C,
    max 0 (a v - a (gluedWNext C v)) + max 0 (a v - a (gluedWPrev C v)) ≤ 7 / 3

set_option maxHeartbeats 2000000 in
lemma budget (P : PhysicalComplex C) (a : GluedVert C → ℝ) (hwall : Wall a) :
    100 * (∑ f ∈ P.K.faces, (faceNormArea f - 1)) +
      110 * (∑ e ∈ polyEdgeSet C.Q, (edgeLen e - 1)) -
      (∑ f ∈ P.K.faces, faceQ (wt a) f) < 200 - 60 * (gluedPlaneTri P).sigma a := by
  have hQ3 : 3 ≤ C.Q.length := C.hstar.len_ge
  have hQnod : C.Q.Nodup := C.hstar.nodup
  let wt : Pt → ℝ := fun p => if h : p ∈ C.V then a (.phys p h) else 0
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
  have hwc := wall_correction_le_gen (fun i : Fin C.Q.length => wt C.Q[i]) (wallHeight C)
    nextFin prevFin hnext_prev hprev_next (linkIncl C) (7 / 3)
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
  have hJ : ∑ e ∈ polyEdgeSet C.Q, (edgeLen e - 1) ≤ 2 * (2 - Real.sqrt 3) * C.Hsum := by
    rw [Finset.sum_sub_distrib, sum_polyEdgeSet_len hQ3 hQnod, Finset.sum_const, nsmul_eq_mul, mul_one,
        polyEdgeSet_card hQ3 hQnod,C.hQ_len,Nat.cast_mul]
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left C.hℓ_lt.le (Nat.cast_nonneg _)) _)
      C.hperim_le_Hsum
  have wall := wall_140_plus_10_Jmix_le_100_Eb C.hHsum_nn hJ C.hEb_ge_Hsum
  change _ - (∑ f ∈ P.K.faces, faceQ wt f) < _
  linarith only [hQ_expand, hwc, wall, physical_disk_budget P, C.hE0_lt2]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyPair -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


abbrev GD (P : PhysicalComplex C) := GluedDart C P

def realD (d : GD P) := d ∈ physDartsFinset P

lemma real_iff (d : GD P) : realD d ↔ ∃ dp : PhysDart C P, d = .phys dp :=
  mem_physDartsFinset_iff P d

lemma real_phys (d : PhysDart C P) : realD (.phys d : GD P) := (real_iff _).mpr ⟨_,rfl⟩

lemma bdry (d : PhysDart C P) : ¬ realD (gluedTwin P (.phys d)) ↔
    ∃ i, d = bdryPhysDart P i := by
  constructor
  · intro h
    by_cases e : s(d.u,d.v) ∈ polyEdgeSet C.Q
    · obtain ⟨i,h1,h2⟩ := (physDart_bdry_iff d).mp e
      exact ⟨_,bdryPhysDart_unique P i d h1 h2⟩
    obtain ⟨dp,hp,_⟩ := gluedTwin_phys_int P d e
    exact (h ((real_iff _).mpr ⟨dp,hp⟩)).elim
  · rintro ⟨i,rfl⟩
    have e : ∃ j : Fin C.Q.length, (bdryPhysDart P i).u = C.Q[j] ∧
        (bdryPhysDart P i).v = C.Q[nextFin j] := ⟨i,rfl,rfl⟩
    rw [real_iff,gluedTwin,dite_eq_left e]
    rintro ⟨a,h⟩; cases h

def Paired (F : GD P → ℝ) : Prop :=
  (∀ d, realD d → realD (gluedTwin P d) → 0 ≤ F d + F (gluedTwin P d)) ∧
  ∀ d : PhysDart C P, ¬ realD (gluedTwin P (.phys d)) → -110 * (dist d.u d.v - 1) ≤ F (.phys d)

lemma Paired.bound {F : GD P → ℝ} (H : Paired F) :
    -110 * (∑ e ∈ polyEdgeSet C.Q, (edgeLen e - 1)) ≤ ∑ d ∈ physDartsFinset P, F d := by
  let S := (physDartsFinset P).filter fun d => realD (gluedTwin P d)
  let B := (physDartsFinset P).filter fun d => ¬ realD (gluedTwin P d)
  have swap : ∀ d ∈ S, gluedTwin P d ∈ S := by
    intro d hd; obtain ⟨h,k⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨k,by
      change realD ((gluedDartTri P).twin ((gluedDartTri P).twin d))
      rw [(gluedDartTri P).twin_invol]; exact h⟩
  have eq : ∑ d ∈ S, F (gluedTwin P d) = ∑ d ∈ S, F d := by
    apply Finset.sum_nbij' (gluedTwin P) (gluedTwin P)
    · exact swap
    · exact swap
    · exact fun d _ => (gluedDartTri P).twin_invol d
    · exact fun d _ => (gluedDartTri P).twin_invol d
    · exact fun _ _ => rfl
  have inside : 0 ≤ ∑ d ∈ S, F d := by
    have p : 0 ≤ ∑ d ∈ S, (F d + F (gluedTwin P d)) :=
      Finset.sum_nonneg fun d hd => H.1 d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
    rw [Finset.sum_add_distrib,eq] at p; linarith
  let f := fun i => (GluedDart.phys (bdryPhysDart P i) : GD P)
  have be : B = Finset.univ.image f := by
    ext d; simp only [B,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,k⟩
      obtain ⟨dp,rfl⟩ := (real_iff _).mp h
      obtain ⟨i,rfl⟩ := (bdry _).mp k
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨real_phys _,(bdry _).mpr ⟨i,rfl⟩⟩
  have inj : Function.Injective f := by
    intro i j h
    have u : C.Q[i] = C.Q[j] := congrArg PhysDart.u (GluedDart.phys.inj h)
    exact Fin.ext ((List.Nodup.getElem_inj_iff C.hstar.nodup).mp u)
  rw [← Finset.sum_filter_add_sum_filter_not (physDartsFinset P) (fun d => realD (gluedTwin P d))]
  apply le_add_of_nonneg_of_le inside
  change _ ≤ ∑ d ∈ B, F d
  rw [be,Finset.sum_image inj.injOn,polyEdgeSet,
    Finset.sum_image (polyEdgeSet_inj C.hstar.len_ge C.hstar.nodup).injOn,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => H.2 (bdryPhysDart P i) ((bdry _).mpr ⟨i,rfl⟩)

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyGap -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


def bank {D V : Type*} (T : DartTri D V) (d : D) := [d,T.nextF d,T.prevF d]

def credit (a : GluedVert C → ℝ) (f : Finset Pt) :=
  100 * (faceNormArea f - 1) - faceQ (wt a) f

def balance (a : GluedVert C → ℝ) (F : GD P → ℝ) : GD P → ℝ
  | .phys d => credit a {d.u,d.v,d.w} -
      (F (.phys d) + F (.phys d.nextF) + F (.phys d.nextF.nextF))
  | .ext _ _ => 0

lemma balance_next (a : GluedVert C → ℝ) (F : GD P → ℝ) (d : GD P) :
    balance a F ((gluedDartTri P).nextF d) = balance a F d := by
  cases d with
  | ext => rfl
  | phys e =>
    change balance a F (.phys e.nextF) = _
    rw [balance,balance,e.nextF_cube,show ({e.nextF.u,e.nextF.v,e.nextF.w} : Finset Pt) =
      {e.u,e.v,e.w} by ext z; simp [PhysDart.nextF]; tauto]
    ring

lemma vzero {d : GD P} (h : ¬ realD d) (a : GluedVert C → ℝ) (F : GD P → ℝ) :
    balance a F d = 0 := by
  cases d with
  | ext => rfl
  | phys e => exact (h (real_phys e)).elim

lemma bank_balance (a : GluedVert C → ℝ) (F : GD P → ℝ) (d : GD P) :
    ((bank (gluedDartTri P) d).map (balance a F)).sum = 3 * balance a F d := by
  simp [bank,DartTri.prevF,balance_next]; ring

lemma faceRepDart_face (P : PhysicalComplex C) (f : Finset Pt)
    (hf : f ∈ P.K.faces) :
    ({(faceRepDart P f hf).u, (faceRepDart P f hf).v, (faceRepDart P f hf).w} : Finset Pt) = f := by
  unfold faceRepDart
  generalize_proofs h
  exact Exists.choose_spec h

set_option maxHeartbeats 1000000 in
lemma total_balance (a : GluedVert C → ℝ) (F : GD P → ℝ) :
    (∑ d ∈ physDartsFinset P, balance a F d) =
      3 * ((∑ f ∈ P.K.faces, credit a f) - ∑ d ∈ physDartsFinset P, F d) := by
  have eq : (∑ d ∈ physDartsFinset P, (balance a F d + 3 * F d)) =
      ∑ f ∈ P.K.faces, 3 * credit a f := by
    rw [← Finset.sum_attach P.K.faces,physDartsFinset,Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun f _ => ?_
      let r := faceRepDart P f.1 f.2
      have h12 : (GluedDart.phys r : GluedDart C P) ≠ .phys r.nextF := fun h => r.nextF_ne (GluedDart.phys.inj h).symm
      have h13 : (GluedDart.phys r : GluedDart C P) ≠ .phys r.nextF.nextF := fun h =>
        r.nextF_ne (by have := congrArg PhysDart.nextF (GluedDart.phys.inj h); rwa [r.nextF_cube] at this)
      have h23 : (GluedDart.phys r.nextF : GluedDart C P) ≠ .phys r.nextF.nextF := fun h =>
        r.nextF.nextF_ne (GluedDart.phys.inj h).symm
      have hf := faceRepDart_face P f.1 f.2
      let d : GD P := .phys r
      change (∑ e ∈ ({d,(gluedDartTri P).nextF d,(gluedDartTri P).nextF ((gluedDartTri P).nextF d)} : Finset (GD P)),
        (balance a F e + 3 * F e)) = _
      rw [Finset.sum_insert (show d ∉ ({(gluedDartTri P).nextF d,(gluedDartTri P).nextF ((gluedDartTri P).nextF d)} : Finset (GD P)) by simp only [Finset.mem_insert,Finset.mem_singleton]; exact fun h => h.elim h12 h13),
        Finset.sum_pair (show (gluedDartTri P).nextF d ≠ (gluedDartTri P).nextF ((gluedDartTri P).nextF d) from h23),balance_next,balance_next,balance_next]
      change (balance a F (.phys r) + 3 * F (.phys r)) +
        ((balance a F (.phys r) + 3 * F (.phys r.nextF)) +
        (balance a F (.phys r) + 3 * F (.phys r.nextF.nextF))) = _
      rw [balance,show ({r.u,r.v,r.w} : Finset Pt) = f.val from hf]; ring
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
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at eq
  linarith

lemma deficit (a : GluedVert C → ℝ) (F : GD P → ℝ) (hwall : Wall a) (H : Paired F) :
    ∑ d ∈ physDartsFinset P, balance a F d < 3 * (200 - 60 * (gluedPlaneTri P).sigma a) := by
  rw [total_balance]
  unfold credit
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [budget P a hwall,H.bound]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyVacancy -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


def patch (P : PhysicalComplex C) (L : List (GD P)) := L.flatMap (bank (gluedDartTri P))

lemma patch_balance (a : GluedVert C → ℝ) (F : GD P → ℝ) (L : List (GD P)) :
    ((patch P L).map (balance a F)).sum = 3 * (L.map (balance a F)).sum := by
  induction L with
  | nil => simp [patch]
  | cons d L ih =>
    rw [show patch P (d :: L) = bank (gluedDartTri P) d ++ patch P L from rfl]
    rw [List.map_append,List.sum_append,bank_balance,ih,List.map_cons,List.sum_cons,mul_add]

theorem vacancy (a : GluedVert C → ℝ) (F : GD P → ℝ) (L : List (GD P))
    (nd : (patch P L).Nodup) (w : Wall a) (h : Paired F)
    (out : ∀ d : GD P, d ∉ patch P L → 0 ≤ balance a F d)
    (inside : 200 - 60 * (gluedPlaneTri P).sigma a ≤ (L.map (balance a F)).sum) : False := by
  let A := (patch P L).toFinset
  let S := physDartsFinset P
  let g := balance a F
  have hv : ∑ d ∈ A \ S, g d = 0 :=
    Finset.sum_eq_zero fun d hd => vzero (Finset.mem_sdiff.mp hd).2 _ _
  have outside : 0 ≤ ∑ d ∈ S \ A, g d :=
    Finset.sum_nonneg fun d hd => out d fun u => (Finset.mem_sdiff.mp hd).2 (List.mem_toFinset.mpr u)
  have split : (∑ d ∈ A, g d) ≤ ∑ d ∈ S, g d := by
    have aux : ∀ U V : Finset (GD P), (∑ d ∈ U \ V, g d) + ∑ d ∈ U ∩ V, g d = ∑ d ∈ U, g d := by
      intro U V
      have e : U \ (U ∩ V) = U \ V := by ext; simp
      rw [← e]; exact Finset.sum_sdiff Finset.inter_subset_left
    have ha := aux A S
    have hs := aux S A
    rw [Finset.inter_comm] at ha
    linarith
  have border := lt_of_le_of_lt split (deficit a F w h)
  unfold A g at border
  rw [List.sum_toFinset _ nd,patch_balance] at border
  linarith

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyEdge -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


def length (d : PhysDart C P) := dist d.u d.v
def angle (d : PhysDart C P) := angleDeg d.u d.w d.v

lemma radius (d : PhysDart C P) : circumradius d.u d.v d.w < 1 := by
  rw [← faceCircumradius_triple d.ne_uv d.ne_uw d.ne_vw]
  exact P.hcircum_lt_one _ d.hface

lemma len_ge (d : PhysDart C P) : 1 ≤ length d :=
  C.hsep d.u_mem d.v_mem d.ne_uv

lemma angles (d : PhysDart C P) : (30 < angle d ∧ angle d < 120) ∧
    (90 < angle d → 2 + 2 * sind (angle d - 90) ≤ (length d)^2) := by
  have h := tri_angles_of_circumradius_lt_one d.hccw.ne'
    (len_ge d.nextF) (len_ge d.nextF.nextF) (len_ge d) (radius d)
  exact ⟨h.2.2.1,h.2.2.2.2.2⟩

lemma ends {d e : PhysDart C P} (h : gluedTwin P (.phys d) = .phys e) :
    e.u = d.v ∧ e.v = d.u := by
  have n : s(d.u,d.v) ∉ polyEdgeSet C.Q := by
    intro b
    obtain ⟨i,hi,hi'⟩ := (physDart_bdry_iff _).mp b
    exact ((bdry d).mpr ⟨i,bdryPhysDart_unique P i d hi hi'⟩) ((real_iff _).mpr ⟨_,h⟩)
  obtain ⟨f,eq,u,v⟩ := gluedTwin_phys_int P d n
  rw [GluedDart.phys.inj (h.symm.trans eq)]
  exact ⟨u,v⟩

lemma delaunay {d e : PhysDart C P} (h : gluedTwin P (.phys d) = .phys e) :
    angle d + angle e ≤ 180 := by
  obtain ⟨u,v⟩ := ends h
  have f : ({d.u,d.v,e.w} : Finset Pt) ∈ P.K.faces := by
    rw [← v,← u,Finset.insert_comm]; exact e.hface
  have n : cross2 d.u d.v e.w < 0 := by
    rw [← v,← u]; have := e.hccw; unfold cross2 at *; linarith
  have a := (inCircleDet_nonpos_iff_angle_sum d.hccw n).mp
    (P.hlocal_del _ _ _ _ d.edge_mem d.hface f d.hccw n)
  unfold angle; rw [u,v,angleDeg_symm d.v]; exact a

def p (d : PhysDart C P) := pFun ((length d)^2) (angle d)
def H (d : PhysDart C P) := Hfun ((length d)^2)

lemma cash (d : PhysDart C P) : 0 ≤ H d ∧ H d + |p d| ≤ 100 * (length d - 1) := by
  obtain ⟨⟨a,b⟩,t⟩ := angles d
  have n := len_ge d
  have e : 1 ≤ (length d)^2 := by nlinarith
  have loss := boundary_loss_le e
  rw [Real.sqrt_sq (by linarith : 0 ≤ length d)] at loss
  exact ⟨Hfun_nonneg e,(add_le_add_right (abs_pFun_le a.le b.le t) _).trans loss⟩

lemma sameLength {d e : PhysDart C P} (h : gluedTwin P (.phys d) = .phys e) :
    length e = length d := by
  obtain ⟨u,v⟩ := ends h
  unfold length; rw [u,v,dist_comm]

lemma p_pair {d e : PhysDart C P} (h : gluedTwin P (.phys d) = .phys e) : 0 ≤ p d + p e := by
  obtain ⟨⟨a,b⟩,t⟩ := angles d
  obtain ⟨⟨a',b'⟩,t'⟩ := angles e
  unfold p; rw [sameLength h] at t' ⊢
  exact pFun_pair_nonneg (delaunay h) a.le a'.le b.le b'.le t t'

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyFee -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


def fee (k : GD P → Option ℝ) : GD P → ℝ
  | .phys d => match k (.phys d) with
    | some b => p d + b * H d
    | none => if realD (gluedTwin P (.phys d)) then 0 else -110 * (length d - 1)
  | .ext _ _ => 0

def compatible : Option ℝ → Option ℝ → Prop
  | some b, some c => 0 ≤ b+c
  | none, none => True
  | _,_ => False

lemma compat_symm {b c} (h : compatible b c) : compatible c b := by
  cases b <;> cases c <;> simp_all [compatible,add_comm]

lemma paired (k : GD P → Option ℝ) (bound : ∀ d t, k d = some t → -1 ≤ t)
    (across : ∀ d, compatible (k d) (k (gluedTwin P d))) : Paired (fee k) := by
  constructor
  · intro d hd he
    obtain ⟨a,rfl⟩ := (real_iff _).mp hd
    obtain ⟨b,e⟩ := (real_iff _).mp he
    have back : gluedTwin P (.phys b) = .phys a := by
      rw [← e]; exact (gluedDartTri P).twin_invol (.phys a)
    have pa := across (.phys a)
    rw [e] at pa ⊢
    have rb := real_phys b
    have ra := real_phys a
    rw [fee,fee]
    cases m : k (.phys a) <;> cases n : k (.phys b) <;> rw [m,n] at pa
    · simp [e,back,rb,ra]
    · contradiction
    · contradiction
    · change 0 ≤ _ + _ at pa
      have h : H b = H a := by unfold H; rw [sameLength e]
      simp only [h]
      linarith only [p_pair e,mul_nonneg pa (cash a).1]
  · intro d hd
    rw [fee]
    cases h : k (.phys d) with
    | none => simp [hd,length]
    | some b =>
      have l := len_ge d
      have ⟨hn,hh⟩ := cash d
      change -110 * (length d - 1) ≤ p d + b * H d
      nlinarith only [l,hh,neg_le_abs (p d),mul_nonneg (sub_nonneg.mpr (bound _ _ h)) hn]

def outside {D V : Type*} (G : PlaneTri D V) (a : V → ℝ) (d : D) :=
  some (1 - max 0 (G.faceExpr a d))

lemma meet {D V : Type*} (G : PlaneTri D V) (a : V → ℝ) (d : D)
    (h : G.faceExpr a d ≤ 2) (e : G.faceExpr a (G.T.twin d) ≤ 2)
    (w : G.edgeExpr a d ≤ 1) :
    compatible (outside G a d) (outside G a (G.T.twin d)) := by
  have he : G.faceExpr a d + G.faceExpr a (G.T.twin d) = 2 * G.edgeExpr a d := by
    unfold PlaneTri.faceExpr PlaneTri.edgeExpr
    rw [oppLeft_twin,show G.T.head (G.T.twin d) = G.T.vert d by unfold DartTri.head; rw [G.T.twin_invol]]
    change _ + (a (G.T.head d) + _ - _) = _
    ring
  unfold outside compatible
  rcases max_choice 0 (G.faceExpr a d) with h1|h1 <;>
    rcases max_choice 0 (G.faceExpr a (G.T.twin d)) with h2|h2 <;>
    rw [h1,h2] <;> linarith

lemma credit_on_edge (a : GluedVert C → ℝ) (k : GD P → Option ℝ) (d : PhysDart C P)
    (hk : k (.phys d) = outside (gluedPlaneTri P) a (.phys d)) :
    fee k (.phys d) = faceEdgeH (wt a) {d.u,d.v,d.w} s(d.u,d.v) +
      faceEdgeP {d.u,d.v,d.w} s(d.u,d.v) := by
  rw [fee,hk,outside,faceEdgeH,faceEdgeP,edgeLen_mk,
    (oppAngle_triple d.ne_uv d.ne_uw d.ne_vw).2.2,
    (faceEdgeQ_triple (wt a) d.ne_uv d.ne_uw d.ne_vw).2.2,add_comm]
  simp only [wt,d.u_mem,d.v_mem,d.w_mem,dite_true]
  unfold PlaneTri.faceExpr DartTri.head
  rw [← (gluedPlaneTri P).T.vert_nextF]
  rfl

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyOutside -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


lemma faceQeq (a : GluedVert C → ℝ) (d : PhysDart C P) :
    faceEdgeQ (wt a) {d.u,d.v,d.w} s(d.u,d.v) = (gluedPlaneTri P).faceExpr a (.phys d) := by
  rw [(faceEdgeQ_triple (wt a) d.ne_uv d.ne_uw d.ne_vw).2.2]
  simp only [wt,d.u_mem,d.v_mem,d.w_mem,dite_true]
  unfold PlaneTri.faceExpr DartTri.head
  rw [← (gluedPlaneTri P).T.vert_nextF]; rfl

lemma exterior (a : GluedVert C → ℝ) (k : GD P → Option ℝ) (d : GD P)
    (h : ∀ e ∈ bank (gluedDartTri P) d, (gluedPlaneTri P).faceExpr a e ≤ 2 ∧
      k e = outside (gluedPlaneTri P) a e) :
    0 ≤ balance a (fee k) d := by
  cases d with
  | ext => exact le_rfl
  | phys t =>
    have h1 := h (.phys t) (by simp [bank])
    have h2 := h (.phys t.nextF) (List.Mem.tail _ (.head _))
    have h3 := h (.phys t.nextF.nextF) (List.Mem.tail _ (List.Mem.tail _ (.head _)))
    let f : Finset Pt := {t.u,t.v,t.w}
    have e2 : ({t.nextF.u,t.nextF.v,t.nextF.w} : Finset Pt) = f := by
      ext; simp [PhysDart.nextF,f]; tauto
    have e3 : ({t.nextF.nextF.u,t.nextF.nextF.v,t.nextF.nextF.w} : Finset Pt) = f := by
      ext; simp [PhysDart.nextF,f]; tauto
    have q1 := faceQeq a t
    have q2 := faceQeq a t.nextF
    have q3 := faceQeq a t.nextF.nextF
    have r1 := credit_on_edge a k t h1.2
    have r2 := credit_on_edge a k t.nextF h2.2
    have r3 := credit_on_edge a k t.nextF.nextF h3.2
    rw [e2] at q2 r2; rw [e3] at q3 r3
    have fe := faceEdges_triple t.ne_uv t.ne_uw t.ne_vw
    have g := facebound_finset (wt := wt a) t.hccw.ne' (len_ge t.nextF)
      (len_ge t.nextF.nextF) (len_ge t) (radius t) (by
        intro e he
        rw [fe] at he
        simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl
        · exact q2.trans_le h2.1
        · exact q3.trans_le h3.1
        · exact q1.trans_le h1.1)
    obtain ⟨a1,a2,a3⟩ := tri_edges_ne t.ne_uv t.ne_uw t.ne_vw
    rw [fe,Finset.sum_insert (by simp [a1,a2]),Finset.sum_pair a3] at g
    unfold f at r2 r3
    rw [balance,credit,r1,r2,r3]
    simp only [PhysDart.nextF]
    linarith only [g]

lemma bank_next {D V : Type*} (T : DartTri D V) {a b : D} (h : b ∈ bank T a) :
    T.nextF b ∈ bank T a := by
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inl (T.nextF_prevF _)

lemma patch_out (L : List (GD P)) {d : GD P} (h : d ∉ patch P L) :
    ∀ e ∈ bank (gluedDartTri P) d, e ∉ patch P L := by
  intro e he hm
  obtain ⟨a,ha,ea⟩ := List.mem_flatMap.mp hm
  apply h
  refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact ea
  · simpa only [(gluedDartTri P).nextF_cube] using bank_next _ (bank_next _ ea)
  · simpa only [(gluedDartTri P).nextF_prevF] using bank_next _ ea

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyComplete -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


def account (L : List (GD P)) (a : GluedVert C → ℝ) (tags : GD P → Option ℝ) (d : GD P) :=
  if d ∈ patch P L then tags d else outside (gluedPlaneTri P) a d

def Standard (P : PhysicalComplex C) (L : List (GD P)) (a : GluedVert C → ℝ) : Prop :=
  Wall a ∧ (∀ d ∉ patch P L, (gluedPlaneTri P).faceExpr a d ≤ 2) ∧
  (∀ d ∉ patch P L, gluedTwin P d ∉ patch P L → (gluedPlaneTri P).edgeExpr a d ≤ 1)

lemma complete (a : GluedVert C → ℝ) (tags : GD P → Option ℝ) (L : List (GD P))
    (nd : (patch P L).Nodup) (w : Standard P L a)
    (lo : ∀ d ∈ patch P L, ∀ t, tags d = some t → -1 ≤ t)
    (local_ok : ∀ d ∈ patch P L, compatible (tags d) (account L a tags (gluedTwin P d)))
    (inside : 200 - 60 * (gluedPlaneTri P).sigma a ≤ (L.map (balance a (fee tags))).sum) :
    False := by
  let k := account L a tags
  have eq : ∀ d ∈ patch P L, k d = tags d := fun d h => ite_eq_left h
  have ex : ∀ d ∉ patch P L, k d = outside (gluedPlaneTri P) a d := fun d h => ite_eq_right h
  refine vacancy a (fee k) L nd w.1 (paired k ?_ ?_) ?_ ?_
  · intro d t h
    by_cases u : d ∈ patch P L
    · exact lo d u t ((eq d u).symm.trans h)
    rw [ex d u,outside,Option.some.injEq] at h
    rw [← h]; have := w.2.1 d u; rcases max_choice 0 ((gluedPlaneTri P).faceExpr a d) with e|e <;>
      rw [e] <;> linarith
  · intro d
    by_cases u : d ∈ patch P L
    · rw [eq d u]; exact local_ok _ u
    by_cases v : gluedTwin P d ∈ patch P L
    · apply compat_symm
      have h := local_ok _ v
      rw [show gluedTwin P (gluedTwin P d) = d from (gluedDartTri P).twin_invol d] at h
      rw [eq _ v]; exact h
    rw [ex _ u,ex _ v]
    exact meet (gluedPlaneTri P) a d (w.2.1 d u) (w.2.1 _ v) (w.2.2 d u v)
  · intro d hd
    exact exterior a k d fun e he => ⟨w.2.1 e (patch_out L hd e he),ex e (patch_out L hd e he)⟩
  · apply inside.trans_eq
    congr 1
    refine List.map_congr_left fun d hd => ?_
    have same : ∀ e ∈ bank (gluedDartTri P) d, fee tags e = fee k e := by
      intro e he
      have H := eq e (List.mem_flatMap.mpr ⟨d,hd,he⟩)
      cases e with
      | ext => rfl
      | phys dp => rw [fee,fee,H]
    cases d with
    | ext => rfl
    | phys dp =>
      rw [balance,balance,same (.phys dp) (.head _),same (.phys dp.nextF) (.tail _ (.head _)),
        same (.phys dp.nextF.nextF) (.tail _ (.tail _ (.head _)))]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux
