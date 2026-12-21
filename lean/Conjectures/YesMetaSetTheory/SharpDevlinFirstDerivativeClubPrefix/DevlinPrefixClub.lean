import Conjectures.YesMetaSetTheory.SharpDevlinFirstDerivativeClubPrefix.DevlinCardinalTypes
import Conjectures.YesMetaSetTheory.SharpDevlinFirstDerivativeClubPrefix.DevlinCardinalPrefixes
import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! # Devlin 第 V 章 §4 的实际前缀及其闭无界枚举 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 首后继点给出共尾度长的连续枚举。枚举的非极限项和高共尾度极限项都在零级前缀。 -/
theoremₛ SharpTailHistory_d.first_prefix_club_l (Z : M.Models ZF)
    {θ U F κ γ b i j U₀ U₁ α : M.Domain} (history : SharpTailHistory_d I θ U F)
    (ord : M.IsOrdinal κ)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (zero : ∀ x, ¬ M.mem x i) (step : M.SuccessorOf j i)
    (iU₀ : M.PairMember I i U₀ F) (jU₁ : M.PairMember I j U₁ F) (hα : M.mem α U₁) :
    ∃ A G μ f R,
      (∀ x, M.mem x A ↔ M.mem x α ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      M.IsSetBijectionFromTo I G α A ∧ M.IsCofinality I μ α ∧ M.mem γ μ ∧
      M.IsCofinalOrdinalSequence I f μ α ∧ M.IsContinuousOrdinalSequence I f μ ∧
      M.IsRangeOf I R f ∧ Ideal.Oc_club_d α R ∧
      (∀ k x, M.PairMember I k x f → ¬ M.IsLimitOrdinal k → M.mem x A) ∧
      ∀ k x ν, M.PairMember I k x f → M.IsCofinality I ν k → M.mem γ ν → M.mem x A := by
  obtain ⟨hU, A, G, cutSpec, bij, cofinal⟩ :=
    (SharpTailHistory_d.first_prefix_l I Z history ord base zero step iU₀ jU₁ α).mp hα
  obtain ⟨μ, threshold, cf⟩ := ((base α).mp hU).2.2.2
  obtain ⟨f, fc, cont, selected⟩ := ZF.cf_normal_cofinal_l I Z cf cofinal.2.1
    (fun x hx => (cofinal.2.2 x).mp hx)
  obtainₛ R, range := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  have club := Ideal.oc_normal_range_club_l I Z fc cont range
  refine ⟨A, G, μ, f, R, cutSpec, bij, cf, threshold, fc, cont, range, club, selected, ?_⟩
  intro k x ν kx cfk high
  obtain ⟨_, indices⟩ := cfk.hasCofinalSequence
  have lim := indices.isLimitOrdinal
  obtain ⟨P, _, restriction, _, pc⟩ := ZF.cf_normal_prefix_l I fc cont lim kx
  obtain ⟨s, sc, reads⟩ := ZF.ordinal_successor_cofinal_l I Z lim
  obtainₛ H, hH, comp := ⟪P ∘ s⟫ via sc.isSetFunctionFromTo, pc.isSetFunctionFromTo
  have hc := pc.isCofinal_composition_l Z I sc hH comp
  have inCut {l y : M.Domain} (ly : M.PairMember I l y H) : M.mem y A := by
    obtain ⟨_, t, lt, ty⟩ := (comp l y).mp ly
    have successor := ((reads l t).mp lt).2
    have ot := lim.1.mem (sc.isSetFunctionFromTo.output_mem_of_pairMember lt)
    have nonlimit : ¬ M.IsLimitOrdinal t := by
      intro hlim
      exact Ideal.Oc_acc_d.not_successor_l (ZF.modelsKP Z) ot successor
        (show Ideal.Oc_acc_d t t from ⟨hlim.2.1.imp fun _ h => ⟨h,h⟩,
          fun v hv => (hlim.2.2 v hv).imp fun _ h => ⟨h.1,h.2,h.1⟩⟩)
    exact selected t y ((restriction.2 t y).mp ty).2 nonlimit
  have typed := sharp_gamma_zero_limit_l I Z cfk high hc.isIncreasing hc.isLimit
    (fun l y ly => ((cutSpec y).mp (inCut ly)).2.2)
  obtain ⟨l, lk⟩ := lim.2.1
  obtain ⟨y, yx, ly⟩ := hH.2.2 l lk
  have by' := ((cutSpec y).mp (inCut ly)).2.1
  exact (cutSpec x).mpr ⟨fc.isSetFunctionFromTo.output_mem_of_pairMember kx,
    hc.isLimitOrdinal.1.transitive y yx b by', typed⟩

end YesMetaZFC.SetTheory.InnerModel
