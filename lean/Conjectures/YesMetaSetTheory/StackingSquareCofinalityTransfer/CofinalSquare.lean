import Conjectures.YesMetaSetTheory.StackingSquareCofinalityTransfer.CofinalProjection

/-! # 将相干方片投到较短的共尾指标上 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The coherent club rows of a square sequence, with no bound on their order types. -/
structure Oc_coherent_square_d (ν F : M.Domain) : Prop where
  graph : M.IsSetFunction I F
  total : ∀ β, M.mem β ν → M.IsLimitOrdinal β → ∃ C, M.PairMember I β C F
  club : ∀ β C, M.mem β ν → M.IsLimitOrdinal β → M.PairMember I β C F → Oc_club_d β C
  cut : ∀ β C, M.mem β ν → M.PairMember I β C F → ∀ α, M.mem α β → Oc_acc_d C α →
    ∃ A, M.PairMember I α A F ∧ ∀ x, M.mem x A ↔ M.mem x C ∧ M.mem x α

set_predicate Oc_projected_square_row_d / oc_projected_square_row_m (e p F j B) in M using I :=
  ⟪∃ y C, Formula.satisfies_orderedPairMem_iff(j,y,e) ∧
    Formula.satisfies_orderedPairMem_iff(y,C,F) ∧ Oc_projected_row_d(p,C,B)⟫

private theoremₛ Oc_cofinal_projection_d.index_lt_l (Z : M.Models ZF)
    {κ ν e p x i y l : M.Domain}
    (proj : Oc_cofinal_projection_d I κ ν e p)
    (cf : M.IsCofinalOrdinalSequence I e κ ν)
    (iy : M.PairMember I i y e) (xl : M.PairMember I x l p)
    (yx : M.mem y x) : M.mem i l := by
  let k := ZF.modelsKP Z
  let ef := cf.isSetFunctionFromTo
  let ko := cf.isIncreasing.1.1.1
  let no := cf.isLimitOrdinal.1
  have ik := ef.input_mem_of_pairMember iy
  have lk := proj.graph.output_mem_of_pairMember xl
  obtain ⟨v,lv,xv⟩ := proj.above xl
  rcases ko.compare_eq_l Z.1 ik lk with eq | il | li
  · subst l
    have e' := ef.1.2 i v y lv iy
    subst v
    exact (xv.elim (fun eq => KP.mem_irrefl_d k y (eq ▸ yx))
      (fun xy => KP.mem_irrefl_d k y ((no.mem (ef.output_mem_of_pairMember iy)).transitive x xy y yx))).elim
  · exact il
  · have vy := cf.isIncreasing.2 l lk i ik li v y lv iy
    have xy := xv.elim (fun eq => eq.symm ▸ vy)
      (fun h => (no.mem (ef.output_mem_of_pairMember iy)).transitive v vy x h)
    exact (KP.mem_irrefl_d k y ((no.mem (ef.output_mem_of_pairMember iy)).transitive x xy y yx)).elim

private theoremₛ Oc_cofinal_projection_d.club_l (Z : M.Models ZF)
    {κ ν e p j y C B : M.Domain}
    (proj : Oc_cofinal_projection_d I κ ν e p)
    (cf : M.IsCofinalOrdinalSequence I e κ ν)
    (norm : M.IsContinuousOrdinalSequence I e κ)
    (lim : M.IsLimitOrdinal j) (jy : M.PairMember I j y e)
    (club : Oc_club_d y C) (row : Oc_projected_row_d I p C B) :
    Oc_club_d j B := by
  let ef := cf.isSetFunctionFromTo
  let ko := cf.isIncreasing.1.1.1
  have jk := ef.input_mem_of_pairMember jy
  refine ⟨⟨fun i ib => ?_, fun i ij acc => ?_⟩, fun i ij => ?_⟩
  · obtain ⟨x,xc,xi⟩ := (row i).mp ib
    exact (proj.below lim jy xi).mpr (club.1.1 x xc)
  · have ik := ko.transitive j jk i ij
    obtain ⟨v,vν,iv⟩ := ef.2.2 i ik
    have vy := cf.isIncreasing.2 i ik j jk ij v y iv jy
    have vc := club.1.2 v vy (Oc_cofinal_projection_d.acc_l I Z proj cf norm row iv acc)
    exact (row i).mpr ⟨v,vc,proj.index_of_value iv⟩
  · have ik := ko.transitive j jk i ij
    obtain ⟨v,vν,iv⟩ := ef.2.2 i ik
    have vy := cf.isIncreasing.2 i ik j jk ij v y iv jy
    obtain ⟨x,xc,vx⟩ := club.2 v vy
    obtain ⟨l,lk,xl⟩ := proj.graph.2.2 x
      (cf.isLimitOrdinal.1.transitive y (ef.output_mem_of_pairMember jy) x (club.1.1 x xc))
    exact ⟨l,(row l).mpr ⟨x,xc,xl⟩,Oc_cofinal_projection_d.index_lt_l I Z proj cf iv xl vx⟩

/-- Replacement forms the projected sequence from its row readback. -/
theoremₛ oc_cofinal_square_project_l (Z : M.Models ZF) {κ ν e p F : M.Domain}
    (cf : M.IsCofinalOrdinalSequence I e κ ν) (norm : M.IsContinuousOrdinalSequence I e κ)
    (proj : Oc_cofinal_projection_d I κ ν e p) (sq : Oc_coherent_square_d I ν F) :
    ∃ G, Oc_coherent_square_d I κ G ∧ ∀ j B, M.PairMember I j B G ↔
      (M.mem j κ ∧ M.IsLimitOrdinal j) ∧ Oc_projected_square_row_d I e p F j B := by
  let ef := cf.isSetFunctionFromTo
  let ko := cf.isIncreasing.1.1.1
  obtainₛ L, stage := ⟪j ∈ κ | Formula.satisfies_isLimitOrdinal_iff(j)⟫
  obtainₛ A, ar, G, gf, read := ⟪j ∈ L ↦ B | Oc_projected_square_row_d(e,p,F,j,B)⟫ using I
  case total =>
    intro j jL
    obtain ⟨jk,lim⟩ := (stage j).mp jL
    obtain ⟨y,yν,jy⟩ := ef.2.2 j jk
    obtain ⟨_,_,_,_,initial⟩ := ZF.cf_normal_prefix_l I cf norm lim jy
    obtain ⟨C,yC⟩ := sq.total y yν initial.isLimitOrdinal
    have club := sq.club y C yν initial.isLimitOrdinal yC
    obtainₛ B, br := ⟪i ∈ j | ∃ x ∈ C, Formula.satisfies_orderedPairMem_iff(x,i,p)⟫ using I
    refine ⟨B,y,C,jy,yC,fun i => (br i).trans ⟨And.right,?_⟩⟩
    rintro ⟨x,xc,xi⟩
    exact ⟨(proj.below lim jy xi).mpr (club.1.1 x xc),x,xc,xi⟩
  case unique =>
    intro j _ B B' h h'
    obtain ⟨y,C,jy,yC,br⟩ := h
    obtain ⟨v,D,jv,vD,br'⟩ := h'
    have ev := ef.1.2 j v y jv jy
    subst v
    have ec := sq.graph.2 y D C vD yC
    subst D
    exact Z.1.eq_of_same_members B B' (fun i => (br i).trans (br' i).symm)
  have rows j B : M.PairMember I j B G ↔
      (M.mem j κ ∧ M.IsLimitOrdinal j) ∧ Oc_projected_square_row_d I e p F j B :=
    (read j B).trans (and_congr (stage j) Iff.rfl)
  refine ⟨G,⟨gf.1,fun j jk lim => (gf.2.2 j ((stage j).mpr ⟨jk,lim⟩)).imp
    fun B h => h.2,?_,?_⟩, rows⟩
  · intro j B _ lim jB
    obtain ⟨y,C,jy,yC,br⟩ := ((rows j B).mp jB).2
    obtain ⟨_,_,_,_,initial⟩ := ZF.cf_normal_prefix_l I cf norm lim jy
    exact Oc_cofinal_projection_d.club_l I Z proj cf norm lim jy
      (sq.club y C (ef.output_mem_of_pairMember jy) initial.isLimitOrdinal yC) br
  · intro j B jk jB i ij acc
    obtain ⟨y,C,jy,yC,br⟩ := ((rows j B).mp jB).2
    have ik := ko.transitive j jk i ij
    have lim := acc.limit_l (ko.mem ik)
    obtain ⟨v,vν,iv⟩ := ef.2.2 i ik
    have vy := cf.isIncreasing.2 i ik j jk ij v y iv jy
    obtain ⟨D,vD,cut⟩ := sq.cut y C (ef.output_mem_of_pairMember jy) yC v vy
      (Oc_cofinal_projection_d.acc_l I Z proj cf norm br iv acc)
    obtain ⟨B',_,iB'⟩ := gf.2.2 i ((stage i).mpr ⟨ik,lim⟩)
    obtain ⟨v',D',iv',v'D',br'⟩ := ((rows i B').mp iB').2
    have ev := ef.1.2 i v' v iv' iv
    subst v'
    have ed := sq.graph.2 v D' D v'D' vD
    subst D'
    refine ⟨B',iB',fun t => (br' t).trans ⟨?_,?_⟩⟩
    · rintro ⟨x,xd,xt⟩
      obtain ⟨xc,xv⟩ := (cut x).mp xd
      exact ⟨(br t).mpr ⟨x,xc,xt⟩,(proj.below lim iv xt).mpr xv⟩
    · rintro ⟨tb,ti⟩
      obtain ⟨x,xc,xt⟩ := (br t).mp tb
      exact ⟨x,(cut x).mpr ⟨xc,(proj.below lim iv xt).mp ti⟩,xt⟩

end YesMetaZFC.SetTheory.Ideal
