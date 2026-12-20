import Conjectures.YesMetaSetTheory.StackingSquareCofinalityTransfer.CofinalSquare
import YesMetaZFC.SetTheory.Ideal.CardinalSquare

/-! # 从投影方片的贯穿恢复原贯穿 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Oc_thread_lift_point_d / oc_thread_lift_point_m (κ e F E x) in M using I :=
  ⟪∃ i ∈ κ, Oc_acc_d(E,i) ∧ ∃ y C, Formula.satisfies_orderedPairMem_iff(i,y,e) ∧
    Formula.satisfies_orderedPairMem_iff(y,C,F) ∧ x ∈ C⟫

/-- A thread of the projected rows yields the union of the original rows at its accumulation indices. -/
theoremₛ oc_cofinal_square_lift_thread_l (Z : M.Models ZF)
    {ω κ ν e p F G E : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (regular : M.IsRegularCardinal I κ)
    (cf : M.IsCofinalOrdinalSequence I e κ ν) (norm : M.IsContinuousOrdinalSequence I e κ)
    (proj : Oc_cofinal_projection_d I κ ν e p)
    (sq : Oc_coherent_square_d I ν F)
    (rows : ∀ i B, M.PairMember I i B G → Oc_projected_square_row_d I e p F i B)
    (thread : Oc_square_thread_d I κ G E) :
    ∃ D, Oc_square_thread_d I ν F D ∧
      (∀ x, M.mem x D ↔ ∃ i, M.mem i κ ∧ Oc_acc_d E i ∧
        ∃ y C, M.PairMember I i y e ∧ M.PairMember I y C F ∧ M.mem x C) ∧
      ∀ i y C, M.mem i κ → Oc_acc_d E i → M.PairMember I i y e → M.PairMember I y C F →
        ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x y := by
  let ef := cf.isSetFunctionFromTo
  let ko := cf.isIncreasing.1.1.1
  let no := cf.isLimitOrdinal.1
  obtain ⟨R, rr, union⟩ := cf.isLimit.2.2
  have rowClub {i y C} (ik : M.mem i κ) (acc : Oc_acc_d E i)
      (iy : M.PairMember I i y e) (yC : M.PairMember I y C F) : Oc_club_d y C := by
    have lim := acc.limit_l (ko.mem ik)
    obtain ⟨_,_,_,_,initial⟩ := ZF.cf_normal_prefix_l I cf norm lim iy
    exact sq.club y C (ef.output_mem_of_pairMember iy) initial.isLimitOrdinal yC
  have source {i} (ik : M.mem i κ) (acc : Oc_acc_d E i) :
      ∃ y C, M.PairMember I i y e ∧ M.PairMember I y C F := by
    obtain ⟨B,iB,_⟩ := thread.2 i ik acc
    obtain ⟨y,C,iy,yC,_⟩ := rows i B iB
    exact ⟨y,C,iy,yC⟩
  have high x (xν : M.mem x ν) : ∃ i y C, M.mem i κ ∧ Oc_acc_d E i ∧ M.mem x y ∧
      M.PairMember I i y e ∧ M.PairMember I y C F := by
    obtain ⟨a,ar,xa⟩ := (union x).mp xν
    obtain ⟨j,ja⟩ := (rr a).mp ar
    obtain ⟨i,ik,ji,acc,_⟩ := oc_common_acc_l I Z hw wk regular
      thread.1.1.1 thread.1.1.1 thread.1.2 thread.1.2 (ef.input_mem_of_pairMember ja)
    obtain ⟨y,C,iy,yC⟩ := source ik acc
    have ay := cf.isIncreasing.2 j (ef.input_mem_of_pairMember ja) i ik ji a y ja iy
    exact ⟨i,y,C,ik,acc,(no.mem (ef.output_mem_of_pairMember iy)).transitive a ay x xa,iy,yC⟩
  have nested {i j y z A C} (ik : M.mem i κ) (jk : M.mem j κ)
      (ij : M.mem i j) (accI : Oc_acc_d E i) (accJ : Oc_acc_d E j)
      (iy : M.PairMember I i y e) (jz : M.PairMember I j z e)
      (yA : M.PairMember I y A F) (zC : M.PairMember I z C F) :
      ∀ x, M.mem x A ↔ M.mem x C ∧ M.mem x y := by
    obtain ⟨B,jB,cutB⟩ := thread.2 j jk accJ
    obtain ⟨v,C',jv,vC',image⟩ := rows j B jB
    have ev := ef.1.2 j v z jv jz
    subst v
    have ec := sq.graph.2 z C' C vC' zC
    subst C'
    have acc : Oc_acc_d B i :=
      ⟨accI.1.imp fun t h => ⟨h.1,(cutB t).mpr
        ⟨h.2,(ko.mem jk).transitive i ij t h.1⟩⟩,
        fun t ti => (accI.2 t ti).imp fun w h => ⟨h.1,h.2.1,(cutB w).mpr
          ⟨h.2.2,(ko.mem jk).transitive i ij w h.1⟩⟩⟩
    have yz := cf.isIncreasing.2 i ik j jk ij y z iy jz
    obtain ⟨A',yA',cut⟩ := sq.cut z C (ef.output_mem_of_pairMember jz) zC y yz
      (Oc_cofinal_projection_d.acc_l I Z proj cf norm image iy acc)
    exact sq.graph.2 y A' A yA' yA ▸ cut
  obtainₛ D, read := ⟪x ∈ ν | Oc_thread_lift_point_d(κ,e,F,E,x)⟫ using I
  have spec x : M.mem x D ↔ ∃ i, M.mem i κ ∧ Oc_acc_d E i ∧
      ∃ y C, M.PairMember I i y e ∧ M.PairMember I y C F ∧ M.mem x C :=
    (read x).trans ⟨And.right,fun h => by
      obtain ⟨i,ik,acc,y,C,iy,yC,xc⟩ := h
      exact ⟨no.transitive y (ef.output_mem_of_pairMember iy) x
        ((rowClub ik acc iy yC).1.1 x xc),i,ik,acc,y,C,iy,yC,xc⟩⟩
  have sub {i y C} (ik : M.mem i κ) (acc : Oc_acc_d E i)
      (iy : M.PairMember I i y e) (yC : M.PairMember I y C F) : M.MemberSubset C D :=
    fun x xc => (spec x).mpr ⟨i,ik,acc,y,C,iy,yC,xc⟩
  have trace i y C (ik : M.mem i κ) (acc : Oc_acc_d E i)
      (iy : M.PairMember I i y e) (yC : M.PairMember I y C F) (x : M.Domain) :
      M.mem x C ↔ M.mem x D ∧ M.mem x y := by
    refine ⟨fun xc => ⟨sub ik acc iy yC x xc,(rowClub ik acc iy yC).1.1 x xc⟩,?_⟩
    rintro ⟨xd,xy⟩
    obtain ⟨j,jk,accJ,z,A,jz,zA,xa⟩ := (spec x).mp xd
    rcases ko.compare_eq_l Z.1 ik jk with eq | ij | ji
    · subst j
      have ez := ef.1.2 i z y jz iy
      subst z
      exact sq.graph.2 y A C zA yC ▸ xa
    · exact (nested ik jk ij acc accJ iy jz yC zA x).mpr ⟨xa,xy⟩
    · exact ((nested jk ik ji accJ acc jz iy zA yC x).mp xa).1
  have atAcc y (yν : M.mem y ν) (acc : Oc_acc_d D y) :
      ∃ i z C, M.mem i κ ∧ Oc_acc_d E i ∧ M.mem y z ∧
        M.PairMember I i z e ∧ M.PairMember I z C F ∧ Oc_acc_d C y := by
    obtain ⟨i,z,C,ik,accI,yz,iz,zC⟩ := high y yν
    have cut x (xy : M.mem x y) (xd : M.mem x D) : M.mem x C :=
      (trace i z C ik accI iz zC x).mpr ⟨xd,
        (no.mem (ef.output_mem_of_pairMember iz)).transitive y yz x xy⟩
    exact ⟨i,z,C,ik,accI,yz,iz,zC,
      ⟨acc.1.imp fun x h => ⟨h.1,cut x h.1 h.2⟩,
        fun x xy => (acc.2 x xy).imp fun t h => ⟨h.1,h.2.1,cut t h.1 h.2.2⟩⟩⟩
  have clubD : Oc_club_d ν D := by
    refine ⟨⟨fun x xd => ((read x).mp xd).1,?_⟩,?_⟩
    · intro y yν acc
      obtain ⟨i,z,C,ik,accI,yz,iz,zC,ac⟩ := atAcc y yν acc
      exact sub ik accI iz zC y ((rowClub ik accI iz zC).1.2 y yz ac)
    · intro x xν
      obtain ⟨i,z,C,ik,accI,xz,iz,zC⟩ := high x xν
      obtain ⟨y,yc,xy⟩ := (rowClub ik accI iz zC).2 x xz
      exact ⟨y,sub ik accI iz zC y yc,xy⟩
  refine ⟨D,⟨clubD,?_⟩,spec,trace⟩
  intro y yν acc
  obtain ⟨i,z,C,ik,accI,yz,iz,zC,ac⟩ := atAcc y yν acc
  obtain ⟨A,yA,cut⟩ := sq.cut z C (ef.output_mem_of_pairMember iz) zC y yz ac
  refine ⟨A,yA,fun x => (cut x).trans ⟨?_,?_⟩⟩
  · rintro ⟨xc,xy⟩
    exact ⟨sub ik accI iz zC x xc,xy⟩
  · rintro ⟨xd,xy⟩
    exact ⟨(trace i z C ik accI iz zC x).mpr ⟨xd,
      (no.mem (ef.output_mem_of_pairMember iz)).transitive y yz x xy⟩,xy⟩

/-- Schimmerling's cofinality transfer for the limit-cardinal case of Stacking 4.1. -/
theoremₛ stacking_square_cofinality_transfer_l (Z : M.Models ZF) {ω κ ν F : M.Domain}
    (hw : M.IsOmega ω) (uncountable : M.mem ω κ) (regular : M.IsRegularCardinal I κ)
    (cofinality : M.IsCofinality I κ ν) (sq : Oc_coherent_square_d I ν F)
    (noThread : ∀ D, ¬ Oc_square_thread_d I ν F D) :
    ∃ G, Oc_coherent_square_d I κ G ∧ ∀ E, ¬ Oc_square_thread_d I κ G E := by
  obtain ⟨_,gc⟩ := cofinality.hasCofinalSequence
  obtain ⟨e,cf,norm,_⟩ := ZF.cf_normal_cofinal_l I Z (S := ν) cofinality
    (fun _ h => h) gc.isLimitOrdinal.2.2
  obtain ⟨p,proj⟩ := oc_cofinal_projection_exists_l I Z cf norm
  obtain ⟨G,coherent,rows⟩ := oc_cofinal_square_project_l I Z cf norm proj sq
  refine ⟨G,coherent,fun E thread => ?_⟩
  obtain ⟨D,threadD,_,_⟩ := oc_cofinal_square_lift_thread_l I Z hw uncountable regular
    cf norm proj sq (fun i B edge => ((rows i B).mp edge).2) thread
  exact noThread D threadD

end YesMetaZFC.SetTheory.Ideal
