import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import Conjectures.YesMetaSetTheory.PredicateFirstCoreStandardParameter.PredicateCoreQueries
import Conjectures.YesMetaSetTheory.PredicateFirstCoreStandardParameter.PredicateCoreUniversality
import Conjectures.YesMetaSetTheory.PredicateFirstCoreStandardParameter.PredicateCoreStandardParameter

theorem Conjectures.YesMetaSetTheory.PredicateFirstCoreStandardParameter :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω A α c C R ρ p H B D j b β V Q e S : M.Domain},
  M.IsOmega ω →
  M.IsOrdinal α →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C →
  YesMetaZFC.SetTheory.Internal.Spred_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c C A R →
  YesMetaZFC.SetTheory.InnerModel.Ra_p1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω c C ρ p →
  YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) A α →
  YesMetaZFC.SetTheory.InnerModel.Ra_c1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A α C ρ p H B D j b →
  YesMetaZFC.SetTheory.InnerModel.Ra_r1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A α c C ρ p β V Q e S →
  (∀ (β L : M.Domain),
  M.IsOrdinal β →
  YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A β C L →
  ∀ (W : M.Domain),
  M.mem W C →
  M.MemberSubset W ρ →
  ∃ v a n F r i e s,
  M.mem v C ∧
  YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) A C
  L p a i s v ∧
  YesMetaZFC.SetTheory.Internal.Ss1_formula_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  ω a n F r ∧
  M.mem i ω ∧
  M.mem e ω ∧
  YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  s e ρ ∧
  ∀ (x : M.Domain), M.mem x W ↔ M.mem x v ∧ M.mem x ρ) →
  have k := YesMetaZFC.SetTheory.ZF.modelsKP Z;
  have I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k;
  ∃ u d T,
  YesMetaZFC.SetTheory.Internal.Spred_d I d B D T ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u p j ∧
  YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω d B ρ u ∧
  (∀ (β L : M.Domain),
  M.IsOrdinal β →
  YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d D β B L →
  ∀ (W : M.Domain),
  M.mem W B →
  M.MemberSubset W ρ →
  ∃ v a n F r i e s,
  M.mem v B ∧
  YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d k D B L u a i s v ∧
  YesMetaZFC.SetTheory.Internal.Ss1_formula_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l k) ω a n F r ∧
  M.mem i ω ∧
  M.mem e ω ∧
  YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l k) s e ρ ∧
  ∀ (x : M.Domain), M.mem x W ↔ M.mem x v ∧ M.mem x ρ) ∧
  YesMetaZFC.SetTheory.InnerModel.Ra_r1_d k ω D b d B ρ u β V Q e S ∧
  (∀ (x : M.Domain), M.mem x V → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j) ∧
  ∃ P,
  YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V P ∧
  YesMetaZFC.SetTheory.InnerModel.Ra_cut_d D V P := by
  exact @YesMetaZFC.SetTheory.InnerModel.Ra_c1_d.standard_parameter_of_acceptable_l
