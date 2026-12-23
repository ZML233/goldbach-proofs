import Conjectures.ArxivProblems.TriangularMinusOne.AssemblyFinish

/-! ### AssemblyCorePlan -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {n m f : ℕ} [NeZero n] [NeZero m] {s : Shape n}

lemma plan_limit {U : Plan s m f} (h : ∀ u, -1 ≤ (U.tag u).getD 0) (u : Slot f) :
    match U.tag u with | some z => -1 ≤ z | none => True := by
  specialize h u
  cases e : U.tag u with
  | none => trivial
  | some t => rw [e] at h; exact h

lemma plan_accept {U : Plan s m f} {R : Grid s}
    (h : ∀ i, (U.tag (U.side i)).isSome = true ∧
      charge R i ≤ 6 * (1+(U.tag (U.side i)).getD 0)) : U.accept R := by
  intro i; specialize h i
  cases e : U.tag (U.side i) with
  | none => rw [e] at h; cases h.1
  | some z => rw [e] at h; exact h.2

def corePlan : Plan hex 6 4 where
  src u := match u.1.val with
    | 0 => match u.2.val with | 0 => 0 | 1 => 2 | _ => 4
    | 1 => match u.2.val with | 0 => 2 | 1 => 0 | _ => 1
    | 2 => match u.2.val with | 0 => 4 | 1 => 2 | _ => 3
    | _ => match u.2.val with | 0 => 0 | 1 => 4 | _ => 5
  rim i := i
  side i := match i.val with | 0 => (3,2) | 1 => (1,1) | 2 => (1,2) | 3 => (2,1) | 4 => (2,2) | _ => (3,1)
  deg i := match i.val with | 0 => 7 | 1 => 5 | 2 => 7 | 3 => 5 | 4 => 7 | _ => 5
  count i := match i.val with | 0 => 3 | 1 => 1 | 2 => 3 | 3 => 1 | 4 => 3 | _ => 1
  row i j := match i.val with
    | 0 => match j with | 0 => (1,1) | 1 => (0,0) | _ => (3,0)
    | 1 => match j with | _ => (1,2)
    | 2 => match j with | 0 => (2,1) | 1 => (0,1) | _ => (1,0)
    | 3 => match j with | _ => (2,2)
    | 4 => match j with | 0 => (3,1) | 1 => (0,2) | _ => (2,0)
    | _ => match j with | _ => (3,2)
  tag u := match u.1.val with
    | 0 => match u.2.val with | 0 => none | 1 => none | _ => none
    | 1 => match u.2.val with | 0 => none | 1 => some (-1) | _ => some (-1)
    | 2 => match u.2.val with | 0 => none | 1 => some (-1) | _ => some (-1)
    | _ => match u.2.val with | 0 => none | 1 => some (-1) | _ => some (-1)

set_option maxHeartbeats 1800000 in
lemma corePlan_valid : corePlan.Valid := by
  constructor <;> first | decide +kernel | apply plan_limit; decide +kernel

set_option maxHeartbeats 1800000 in
lemma corePlan_routes : corePlan.routed := by
  unfold Plan.routed; decide +kernel

lemma core_accept : corePlan.accept (hexGrid 4) := by
  apply plan_accept; decide +kernel

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyCoreBound -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


lemma phys_exception {v : GluedVert C} (h : (gluedPlaneTri P).deg v ≠ 6) : v ∈ gluedPhysV C := by
  by_contra e; exact h ((gluedPhysPlane P).deg_eq_six_of_notMem v e)

lemma all_core (H : Fit P corePlan) (i : Fin 6) : H.v i ∈ gluedPhysV C := by
  apply phys_exception (P := P); rw [H.deg]
  revert i; decide +kernel

set_option maxHeartbeats 1500000 in
lemma coreBound (H : Fit P corePlan) : False := by
  obtain ⟨X,a,A⟩ := H.paint (hexGrid 4)
  have w0 : a (H.v 0) = 4/3 := by
    have t := H.weight A 0
    change a (H.v 0) = ((8:ℤ):ℝ) / 6 at t
    norm_num at t; linarith
  have w1 : a (H.v 1) = 0 := by
    have t := H.weight A 1
    change a (H.v 1) = ((0:ℤ):ℝ) / 6 at t
    norm_num at t; linarith
  have w2 : a (H.v 2) = 4/3 := by
    have t := H.weight A 2
    change a (H.v 2) = ((8:ℤ):ℝ) / 6 at t
    norm_num at t; linarith
  have w3 : a (H.v 3) = 0 := by
    have t := H.weight A 3
    change a (H.v 3) = ((0:ℤ):ℝ) / 6 at t
    norm_num at t; linarith
  have w4 : a (H.v 4) = 4/3 := by
    have t := H.weight A 4
    change a (H.v 4) = ((8:ℤ):ℝ) / 6 at t
    norm_num at t; linarith
  have w5 : a (H.v 5) = 0 := by
    have t := H.weight A 5
    change a (H.v 5) = ((0:ℤ):ℝ) / 6 at t
    norm_num at t; linarith
  have sig : (gluedPlaneTri P).sigma a = 4 := by
    rw [H.sum]
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one]
    norm_num [corePlan,w0,w1,w2,w3,w4,w5,Fin.reduceFinMk]
  have ph := all_core H
  let T := gluedDartTri P
  have ear0 : Ear a H.tags (H.arc (0,0)) (H.arc (1,0)) := by
    refine ⟨H.across (u := (0,0)) (v := (1,0)) rfl rfl,H.real ph _,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [H.src]; exact w2
    · rw [H.dst]; exact w0
    · rw [H.tip]; exact w1
    · exact H.tag _
    · exact H.tag _
    · exact H.tag (1,1)
    · exact H.tag (1,2)
  have ear1 : Ear a H.tags (H.arc (0,1)) (H.arc (2,0)) := by
    refine ⟨H.across (u := (0,1)) (v := (2,0)) rfl rfl,H.real ph _,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [H.src]; exact w4
    · rw [H.dst]; exact w2
    · rw [H.tip]; exact w3
    · exact H.tag _
    · exact H.tag _
    · exact H.tag (2,1)
    · exact H.tag (2,2)
  have ear2 : Ear a H.tags (H.arc (0,2)) (H.arc (3,0)) := by
    refine ⟨H.across (u := (0,2)) (v := (3,0)) rfl rfl,H.real ph _,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [H.src]; exact w0
    · rw [H.dst]; exact w4
    · rw [H.tip]; exact w5
    · exact H.tag _
    · exact H.tag _
    · exact H.tag (3,1)
    · exact H.tag (3,2)
  have z := central (d := H.arc (0,0)) (H.real ph _) (by rw [H.src]; exact w0)
    (by rw [H.dst]; exact w2) (by rw [H.tip]; exact w4) ear0 ear1 ear2
  apply H.allPhys A core_accept corePlan_routes ph
  rw [sig]
  change 200 - 60 * (4:ℝ) ≤ balance a (fee H.tags) (H.arc (0,0)) +
    (balance a (fee H.tags) (H.arc (1,0)) + (balance a (fee H.tags) (H.arc (2,0)) +
    (balance a (fee H.tags) (H.arc (3,0)) + 0)))
  linarith only [z]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyCoreEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


lemma separate {D V : Type*} {B : PhysPlane D V} {x y z : V} {p q r : D}
    (h : Core7 B x y z p q r) : B.toPlaneTri.oppRight p ≠ B.toPlaneTri.oppRight r := by
  rw [← h.first,← h.rot.rot.first,← h.five]
  exact fun e => (by decide : (1:Fin 7) ≠ 5) (nbr7_inj B.toSimplePlaneTri h.dx h.vp e)

lemma neg_bound {D V : Type*} (B : PhysPlane D V) (hp : B.toPlaneTri.totalP = 3) :
    B.negVerts.card ≤ 3 := by
  rcases excess_three_neg B hp with ⟨a,b,_,_,_,h⟩|⟨a,b,c,_,_,_,_,_,_,h⟩
  · rw [h]; exact le_trans (Finset.card_insert_le _ _) (by simp)
  · rw [h]; exact le_trans (Finset.card_insert_le _ _) (by
      have := Finset.card_insert_le b ({c} : Finset V); simp at this; omega)

lemma six_inj {V : Type*} (g : V → ℕ) (x a y b z c : V)
    (nd : [x,y,z].Nodup) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : g x = 7) (v : g y = 7) (w : g z = 7) (l : g a = 5) (m : g b = 5) (n : g c = 5) :
    Function.Injective ![x,a,y,b,z,c] := by
  simp at nd
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind

set_option maxHeartbeats 1200000 in
theorem no_three (P : PhysicalComplex C) (hp : (gluedPlaneTri P).totalP = 3) : False := by
  let B := gluedPhysPlane P
  let T := gluedDartTri P
  obtain ⟨x,y,z,p,q,r,h,da,db,dc⟩ := prop_p3 (gluedHomotopyDiskPlane P) B rfl hp
  let a := B.toPlaneTri.oppRight p
  let b := B.toPlaneTri.oppRight q
  let c := B.toPlaneTri.oppRight r
  change B.deg a = 5 at da
  change B.deg b = 5 at db
  change B.deg c = 5 at dc
  have ab : a ≠ b := (separate h.rot).symm
  have ac : a ≠ c := separate h
  have bc : b ≠ c := (separate h.rot.rot).symm
  have N : ({a,b,c} : Finset (GluedVert C)) = B.negVerts := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      apply B.mem_negVerts_iff.mpr
      rcases hu with rfl|rfl|rfl <;> omega
    · apply (neg_bound B hp).trans
      rw [Finset.card_insert_of_notMem (by simp [ab,ac]),Finset.card_pair bc]
  let v : Fin 6 → GluedVert C := ![x,a,y,b,z,c]
  let d : Fin 4 → GD P := ![p,T.twin p,T.twin q,T.twin r]
  refine coreBound (P := P) ⟨v,d,corePlan_valid,
    six_inj B.deg x a y b z c h.nd ab ac bc h.dx h.dy h.dz da db dc,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact h.dx
    · exact da
    · exact h.dy
    · exact db
    · exact h.dz
    · exact dc
  · intro u hu
    rcases h.toTriple7.only (u := u) hu with e|e|e|e
    · exact ⟨0,e.symm⟩
    · exact ⟨2,e.symm⟩
    · exact ⟨4,e.symm⟩
    rw [← N] at e
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with e|e|e
    · exact ⟨1,e.symm⟩
    · exact ⟨3,e.symm⟩
    · exact ⟨5,e.symm⟩
  · intro i; fin_cases i
    · exact ⟨h.vp,h.head,h.left⟩
    · exact ⟨h.head,(flipHead T p).trans h.vp,rfl⟩
    · exact ⟨h.rot.head,(flipHead T q).trans h.vq,rfl⟩
    · exact ⟨h.rot.rot.head,(flipHead T r).trans h.vr,rfl⟩

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux
