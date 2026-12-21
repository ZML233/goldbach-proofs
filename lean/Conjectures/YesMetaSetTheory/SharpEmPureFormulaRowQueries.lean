import YesMetaZFC.Model.SetTheory.EM.BlueprintLong
import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.ReverseRealizationUniform
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowFormula
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowAtom
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowQuery
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintQueryCertificate
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintQueryGraph
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintQueryPlace
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.PureFormulaRowQuery
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.PureFormulaRowRelation

theorem Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω α B B₀ A o p l w k v a i m len F r
      a' i' m' len' F' r' d₀ h : M.Domain} {d : Nat}
    (hw : M.IsOmega ω) (standard : YesMetaZFC.SetTheory.Internal.Omega_std_d (M := M) ω)
    (abc : YesMetaZFC.SetTheory.Internal.Ep_alphabet_d (M := M) α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (label : YesMetaZFC.SetTheory.KPair_d M l a i) (iω : M.mem i ω) (form : YesMetaZFC.SetTheory.Internal.Sformula_d I ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo I w m A)
    (label' : YesMetaZFC.SetTheory.KPair_d M k a' i') (iω' : M.mem i' ω)
    (form' : YesMetaZFC.SetTheory.Internal.Sformula_d I ω a' len' F' r')
    (mω' : M.mem m' ω) (word' : M.IsSetFunctionFromTo I v m' A)
    (nd : YesMetaZFC.SetTheory.Internal.Num_d (M := M) d d₀)
    (support : (YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M) d₀ α h ∧
      M.IsIncreasingOrdinalSequence I h d₀ ∧
      (∀ a, (∃ j, entry j a h) ↔
        (YesMetaZFC.SetTheory.Internal.Bl_uses_d (M := M) p w a ∨
          YesMetaZFC.SetTheory.Internal.Bl_uses_d (M := M) p v a))))
    (member : Bool),
    ∃ (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 d) (a₀ len₀ F₀ r₀ : M.Domain) (coordsCode : Fin d → M.Domain),
      φ.FreeClosed ∧ YesMetaZFC.SetTheory.Internal.Sformula_d I ω a₀ len₀ F₀ r₀ ∧
      (∀ j, YesMetaZFC.SetTheory.Internal.Num_d (M := M) j.val (coordsCode j)) ∧
      YesMetaZFC.SetTheory.Internal.Scompile_d I ω len₀ F₀ r₀ coordsCode φ ∧
      ∀ {c X R n s f : M.Domain} (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
        (tr : M.TransitiveSet X) (hB : M.mem B X)
        (empty : ∀ x, ¬ M.mem x B)
        (nw : M.mem n ω) (bound : YesMetaZFC.SetTheory.Internal.Sbound_d I F₀ n)
        (sf : M.IsSetFunctionFromTo I s n X)
        (place : (∀ j a, entry j a h → ∀ x, (entry j x s ↔ entry a x f)))
        (coords : Fin d → (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) source.1.2.1).Domain)
        (entries : ∀ j q, YesMetaZFC.SetTheory.Internal.Num_d (M := M) j.val q → entry q (coords j).val s),
        YesMetaZFC.SetTheory.Internal.Sft_query_d I ω X R a₀ s ↔
          ∃ x y, YesMetaZFC.SetTheory.Internal.Ep_eval_d I ω c X B o p l w f x ∧
            YesMetaZFC.SetTheory.Internal.Ep_eval_d I ω c X B o p k v f y ∧
            (if member then M.mem x y else x = y) := by
  intro M Z
  dsimp only
  intro ω α B B₀ A o p l w k v a i m len F r
    a' i' m' len' F' r' d₀ h d hw standard abc base
    label iω form mω word label' iω' form' mω' word' nd support member
  exact YesMetaZFC.SetTheory.Internal.bl_row_query_program_l Z hw standard abc base
    label iω form mω word label' iω' form' mω' word' nd support member
