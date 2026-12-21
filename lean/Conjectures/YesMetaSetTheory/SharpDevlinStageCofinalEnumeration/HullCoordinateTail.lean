import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullTermCofinality
import YesMetaZFC.SetTheory.Ord.CardinalTail

/-! # 正则长度的坐标尾段保有原序型 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 保留指定坐标及其后的坐标，以原正则基数重编号，并返回实际递增双射。 -/
theoremₛ sharp_regular_coordinate_tail_l (Z : M.Models ZF) {θ H E i t : M.Domain}
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (it : Rd_entry_d i t E) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ V G, (∀ y, M.mem y V ↔ M.mem y H ∧ (t = y ∨ M.mem t y)) ∧
      M.IsSetBijectionFromTo I G θ V ∧ M.IsIncreasingOrdinalSequence I G θ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let fe := enum.1.1
  have oθ := reg.1.1
  have iθ := fe.input_mem_of_pairMember it
  have tord := inc.1.2 i iθ t it
  obtainₛ σ, step := ⟪succₛ(θ)⟫ via k
  obtain_dep ⟨r, index, last⟩ := ot_cardinal_tail_l I Z reg iθ step
  obtainₛ q, restriction := ⟪r ↾ θ⟫ using I
  have qf := restriction.isSetFunctionFromTo index.inject.1 (index.ordinal.transitive θ step.predecessor_mem)
  have qθ : M.IsSetFunctionFromTo I q θ θ := ⟨qf.1, qf.2.1, fun j hj =>
    (qf.2.2 j hj).imp fun a h => ⟨(index.order j θ a θ ((restriction.2 j a).mp h.2).2 last).mp hj, h.2⟩⟩
  obtainₛ G, gf, graph := ⟪E ∘ q⟫ via qθ, fe
  obtainₛ V, range := ⟪ranₛ(G)⟫
  have read {j y} (jy : Rd_entry_d j y G) := (graph j y).mp jy
  have vH (y : M.Domain) (hy : M.mem y H) : M.IsOrdinal y := by
    obtain_dep ⟨j, hj, jy⟩ := enum.2 y hy
    exact inc.1.2 j hj y jy
  have spec y : M.mem y V ↔ M.mem y H ∧ (t = y ∨ M.mem t y) := by
    constructor
    · intro hy
      obtain_dep ⟨j, jy⟩ := (range y).mp hy
      obtain_dep ⟨_, a, ja, ay⟩ := read jy
      have ra := ((restriction.2 j a).mp ja).2
      refine ⟨fe.output_mem_of_pairMember ay, ?_⟩
      exact ((index.range a).mp ⟨j, ra⟩).2.elim
        (fun eq => Or.inl (fe.1.2 i t y it (eq.symm ▸ ay)))
        (fun ia => Or.inr (inc.2 i iθ a (fe.input_mem_of_pairMember ay) ia t y it ay))
    · rintro ⟨hy, ty⟩
      obtain_dep ⟨a, ha, ay⟩ := enum.2 y hy
      have ia : i = a ∨ M.mem i a := by
        rcases KP.ordinal_trichotomy_l k (oθ.mem iθ) (oθ.mem ha) with eq | lt | gt
        · exact Or.inl eq
        · exact Or.inr lt
        · have yt := inc.2 a ha i iθ gt y t ay it
          exact (ty.elim (fun eq => KP.mem_irrefl_d k t (eq.symm ▸ yt))
            (fun edge => KP.mem_irrefl_d k t (tord.transitive y yt t edge))).elim
      obtain_dep ⟨j, ja⟩ := (index.range a).mpr ⟨index.ordinal.transitive θ step.predecessor_mem a ha, ia⟩
      have jθ := (index.order j θ a θ ja last).mpr ha
      exact (range y).mpr ⟨j, (graph j y).mpr ⟨jθ, a, (restriction.2 j a).mpr ⟨jθ, ja⟩, ay⟩⟩
  have gV : M.IsSetFunctionFromTo I G θ V := ⟨gf.1, gf.2.1, fun j hj =>
    (gf.2.2 j hj).imp fun y h => ⟨(range y).mpr ⟨j, h.2⟩, h.2⟩⟩
  have increasing : M.IsIncreasingOrdinalSequence I G θ := by
    refine ⟨⟨⟨oθ, gf.1, gf.2.1⟩, fun _ _ y jy => vH y (gf.output_mem_of_pairMember jy)⟩, ?_⟩
    intro a ha b hb ab y z ay bz
    obtain_dep ⟨_, r, ar, ry⟩ := read ay
    obtain_dep ⟨_, s, bs, sz⟩ := read bz
    have rs := (index.order a b r s ((restriction.2 a r).mp ar).2 ((restriction.2 b s).mp bs).2).mp ab
    exact inc.2 r (fe.input_mem_of_pairMember ry) s (fe.input_mem_of_pairMember sz) rs y z ry sz
  refine ⟨V, G, spec, ⟨⟨gV, ?_⟩, fun y hy => ((range y).mp hy).imp fun j jy =>
    ⟨gV.input_mem_of_pairMember jy, jy⟩⟩, increasing⟩
  intro a b y ay by'
  have ha := gf.input_mem_of_pairMember ay
  have hb := gf.input_mem_of_pairMember by'
  rcases oθ.compare_eq_l Z.1 ha hb with eq | ab | ba
  · exact eq
  · exact (KP.mem_irrefl_d k y (increasing.2 a ha b hb ab y y ay by')).elim
  · exact (KP.mem_irrefl_d k y (increasing.2 b hb a ha ba y y by' ay)).elim

end YesMetaZFC.SetTheory.InnerModel
