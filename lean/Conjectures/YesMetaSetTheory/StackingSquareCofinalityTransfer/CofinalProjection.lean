import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! # 方片行沿连续共尾列的投影

把每个序数送到第一个值不小于它的共尾列指标。非零极限指标处，严格初段的
原像与相应共尾值的严格初段相等。把闭集投到指标上时，这一等式回读其积点。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Oc_thread_above_d / oc_thread_above_m (e x i) in M using I :=
  ⟪∃ y, Formula.satisfies_orderedPairMem_iff(i,y,e) ∧
    (Formula.satisfies_extensionalEq_iff_eq(x,y) ∨ x ∈ y)⟫

private set_predicate Oc_thread_ceiling_d / oc_thread_ceiling_m (κ e x i) in M using I :=
  ⟪i ∈ κ ∧ Oc_thread_above_d(e,x,i) ∧ ∀ j ∈ i, ¬ Oc_thread_above_d(e,x,j)⟫

structure Oc_cofinal_projection_d (κ ν e p : M.Domain) : Prop where
  graph : M.IsSetFunctionFromTo I p ν κ
  above : ∀ {x i}, M.PairMember I x i p →
    ∃ y, M.PairMember I i y e ∧ (x = y ∨ M.mem x y)
  earlier : ∀ {x i j y}, M.PairMember I x i p → M.mem j i →
    M.PairMember I j y e → M.mem y x
  index_of_value : ∀ {i y}, M.PairMember I i y e → M.PairMember I y i p
  below : ∀ {j y x i}, M.IsLimitOrdinal j → M.PairMember I j y e →
    M.PairMember I x i p → (M.mem i j ↔ M.mem x y)

/-- Construct the actual map to the least index whose value is at least the input. -/
theoremₛ oc_cofinal_projection_exists_l (Z : M.Models ZF) {κ ν e : M.Domain}
    (cofinal : M.IsCofinalOrdinalSequence I e κ ν)
    (normal : M.IsContinuousOrdinalSequence I e κ) :
    ∃ p, Oc_cofinal_projection_d I κ ν e p := by
  let k := ZF.modelsKP Z
  let eo := cofinal.isLimitOrdinal.1
  let ko := cofinal.isIncreasing.1.1.1
  let ef := cofinal.isSetFunctionFromTo
  obtain ⟨R, range, union⟩ := cofinal.isLimit.2.2
  obtainₛ p, pf, spec := ⟪x ∈ ν ↦ i ∈ κ | Oc_thread_ceiling_d(κ,e,x,i)⟫ using I
  case total =>
    intro x xv
    obtainₛ A, read := ⟪i ∈ κ | Oc_thread_above_d(e,x,i)⟫ using I
    obtain ⟨v, vr, xv'⟩ := (union x).mp xv
    obtain ⟨j, jv⟩ := (range v).mp vr
    obtain ⟨i, iA, least⟩ := ko.least_eq_l Z.1 (fun t ht => ((read t).mp ht).1)
      ⟨j, (read j).mpr ⟨ef.input_mem_of_pairMember jv, v, jv, Or.inr xv'⟩⟩
    refine ⟨i, ((read i).mp iA).1, ((read i).mp iA).2, fun t ti h => ?_⟩
    have tk := ko.transitive i ((read i).mp iA).1 t ti
    exact (least t ((read t).mpr ⟨tk,h⟩)).elim
      (fun eq => KP.mem_irrefl_d k i (eq.symm ▸ ti))
      (fun it => KP.mem_irrefl_d k i ((ko.mem ((read i).mp iA).1).transitive t ti i it))
  case unique =>
    intro x _ i j hi hj
    rcases ko.compare_eq_l Z.1 hi.1 hj.1 with eq | ij | ji
    · exact eq
    · exact (hj.2.2 i ij hi.2.1).elim
    · exact (hi.2.2 j ji hj.2.1).elim
  case bound => exact fun _ _ _ h => h.1
  have read {x i} (xi : M.PairMember I x i p) : Oc_thread_ceiling_d I κ e x i :=
    ((spec x i).mp xi).2
  have earlier {x i j y} (xi : M.PairMember I x i p) (ji : M.mem j i)
      (jy : M.PairMember I j y e) : M.mem y x := by
    have no := (read xi).2.2 j ji
    rcases eo.compare_eq_l Z.1 (pf.input_mem_of_pairMember xi)
      (ef.output_mem_of_pairMember jy) with eq | xy | yx
    · exact (no ⟨y,jy,Or.inl eq⟩).elim
    · exact (no ⟨y,jy,Or.inr xy⟩).elim
    · exact yx
  refine ⟨p, pf, fun xi => (read xi).2.1, earlier, ?_, ?_⟩
  · intro i y iy
    have ik := ef.input_mem_of_pairMember iy
    refine (spec y i).mpr ⟨ef.output_mem_of_pairMember iy, ik, ⟨y,iy,Or.inl rfl⟩, ?_⟩
    intro j ji
    rintro ⟨v,jv,le⟩
    have vy := cofinal.isIncreasing.2 j (ef.input_mem_of_pairMember jv) i ik ji v y jv iy
    exact le.elim
      (fun eq => KP.mem_irrefl_d k y (eq.symm ▸ vy))
      (fun yv => KP.mem_irrefl_d k y ((eo.mem (ef.output_mem_of_pairMember iy)).transitive v vy y yv))
  · intro j y x i lim jy xi
    constructor
    · intro ij
      obtain ⟨v,iv,xv⟩ := (read xi).2.1
      have vy := cofinal.isIncreasing.2 i (pf.output_mem_of_pairMember xi) j
        (ef.input_mem_of_pairMember jy) ij v y iv jy
      exact xv.elim (fun eq => eq.symm ▸ vy)
        (fun h => (eo.mem (ef.output_mem_of_pairMember jy)).transitive v vy x h)
    · intro xy
      obtain ⟨F,R',res,rr,pc⟩ := ZF.cf_normal_prefix_l I cofinal normal lim jy
      obtain ⟨v,vr,xv⟩ := ((pc.range_isCofinalSubset Z.1 rr).2.2 x).mp xy
      obtain ⟨t,tv⟩ := (rr v).mp vr
      obtain ⟨tj,tv⟩ := (res.2 t v).mp tv
      have tk := ko.transitive j (ef.input_mem_of_pairMember jy) t tj
      rcases ko.compare_eq_l Z.1 (pf.output_mem_of_pairMember xi) tk with eq | it | ti
      · exact eq.symm ▸ tj
      · exact (ko.mem (ef.input_mem_of_pairMember jy)).transitive t tj i it
      · exact ((read xi).2.2 t ti ⟨v,tv,Or.inr xv⟩).elim

/-- The image of a row is read by actual edges of the projection graph. -/
set_predicate Oc_projected_row_d / oc_projected_row_m (p C B) in M using I :=
  ⟪∀ i, i ∈ B ↔ ∃ x ∈ C, Formula.satisfies_orderedPairMem_iff(x,i,p)⟫

/-- An accumulation point of a projected row reads back to an original one. -/
theoremₛ Oc_cofinal_projection_d.acc_l (Z : M.Models ZF) {κ ν e p C B j y : M.Domain}
    (proj : Oc_cofinal_projection_d I κ ν e p)
    (cofinal : M.IsCofinalOrdinalSequence I e κ ν)
    (normal : M.IsContinuousOrdinalSequence I e κ)
    (row : Oc_projected_row_d I p C B) (jy : M.PairMember I j y e)
    (acc : Oc_acc_d B j) : Oc_acc_d C y := by
  let ef := cofinal.isSetFunctionFromTo
  have lim := acc.limit_l (cofinal.isIncreasing.1.1.1.mem (ef.input_mem_of_pairMember jy))
  obtain ⟨F,R,res,rr,pc⟩ := ZF.cf_normal_prefix_l I cofinal normal lim jy
  have unbounded t (ty : M.mem t y) : ∃ x, M.mem x y ∧ M.mem t x ∧ M.mem x C := by
    obtain ⟨v,vr,tv⟩ := ((pc.range_isCofinalSubset Z.1 rr).2.2 t).mp ty
    obtain ⟨i,iv⟩ := (rr v).mp vr
    obtain ⟨ij,iv⟩ := (res.2 i v).mp iv
    obtain ⟨l,lj,il,lb⟩ := acc.2 i ij
    obtain ⟨x,xc,xl⟩ := (row l).mp lb
    have xy := (proj.below lim jy xl).mp lj
    have vx := proj.earlier xl il iv
    exact ⟨x,xy,(cofinal.isLimitOrdinal.1.mem (proj.graph.input_mem_of_pairMember xl)).transitive
      v vx t tv,xc⟩
  obtain ⟨t,ty⟩ := pc.isLimitOrdinal.2.1
  exact ⟨(unbounded t ty).imp fun x h => ⟨h.1,h.2.2⟩,unbounded⟩

end YesMetaZFC.SetTheory.Ideal
