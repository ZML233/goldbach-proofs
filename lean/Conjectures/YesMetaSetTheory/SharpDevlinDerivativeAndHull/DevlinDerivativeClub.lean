import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativePrefix
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeClosure
import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! # Devlin V.4.2 各导集前缀的连续枚举 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任意较早行的前缀都给出连续共尾列。非极限位置及高共尾度的极限位置取值于该前缀。 -/
theoremₛ SharpTailHistory_d.derivative_prefix_club_l (Z : M.Models ZF)
    {θ U F κ γ b i j V W α : M.Domain} (history : SharpTailHistory_d I θ U F)
    (ord : M.IsOrdinal κ)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (ij : M.mem i j) (iV : M.PairMember I i V F) (jW : M.PairMember I j W F) (hα : M.mem α W) :
    ∃ A r μ f R,
      (∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x α) ∧ Or_subset_rank_d I A α r ∧
      M.IsCofinalSubset A α ∧ M.IsCofinality I μ α ∧ M.mem γ μ ∧
      M.IsCofinalOrdinalSequence I f μ α ∧ M.IsContinuousOrdinalSequence I f μ ∧
      M.IsRangeOf I R f ∧ Ideal.Oc_club_d α R ∧
      (∀ k x, M.PairMember I k x f → ¬ M.IsLimitOrdinal k → M.mem x A) ∧
      ∀ k x ν, M.PairMember I k x f → M.IsCofinality I ν k → M.mem γ ν → M.mem x A := by
  obtain ⟨A, r, cut, cofinal, rank⟩ :=
    SharpTailHistory_d.derivative_prefix_order_l I Z history base ij iV jW α hα
  have αU := ((history.read j W jW α).mp hα).1
  obtain ⟨ακ, _, typed⟩ := (base α).mp αU
  obtain ⟨μ, threshold, cf⟩ := typed.2
  obtain ⟨f, fc, cont, selected⟩ := ZF.cf_normal_cofinal_l I Z cf cofinal.2.1
    (fun x hx => (cofinal.2.2 x).mp hx)
  obtainₛ R, range := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  refine ⟨A, r, μ, f, R, cut, rank, cofinal, cf, threshold, fc, cont, range,
    Ideal.oc_normal_range_club_l I Z fc cont range, selected, ?_⟩
  intro k x ν kx cfk high
  obtain ⟨_, indices⟩ := cfk.hasCofinalSequence
  have lim := indices.isLimitOrdinal
  obtain ⟨P, _, restriction, _, pc⟩ := ZF.cf_normal_prefix_l I fc cont lim kx
  obtain ⟨s, sc, reads⟩ := ZF.ordinal_successor_cofinal_l I Z lim
  obtainₛ G, hG, comp := ⟪P ∘ s⟫ via sc.isSetFunctionFromTo, pc.isSetFunctionFromTo
  have hc := pc.isCofinal_composition_l Z I sc hG comp
  have values (l y : M.Domain) (ly : M.PairMember I l y G) : M.mem y V := by
    obtain ⟨_, t, lt, ty⟩ := (comp l y).mp ly
    have successor := ((reads l t).mp lt).2
    have nonlimit : ¬ M.IsLimitOrdinal t := by
      intro hlim
      obtain ⟨a, aT, la⟩ := hlim.2.2 l successor.predecessor_mem
      rcases (successor a).mp aT with al | same
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) l
          ((hlim.1.mem successor.predecessor_mem).transitive a al l la)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) l (Z.1.eq_of_same_members a l same ▸ la)
    exact ((cut y).mp (selected t y ((restriction.2 t y).mp ty).2 nonlimit)).1
  have xα := fc.isSetFunctionFromTo.output_mem_of_pairMember kx
  exact (cut x).mpr ⟨SharpTailHistory_d.derivative_cofinal_limit_l I Z history base iV
    (ord.transitive α ακ x xα) cfk high hc values, xα⟩

end YesMetaZFC.SetTheory.InnerModel
