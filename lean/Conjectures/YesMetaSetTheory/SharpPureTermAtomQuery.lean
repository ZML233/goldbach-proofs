import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintTermFormula
import Conjectures.YesMetaSetTheory.SharpPureTermAtomQuery.PureFormulaTermQuery

theorem Conjectures.YesMetaSetTheory.SharpPureTermAtomQuery :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω T : M.Domain} {d : Nat} (member : Bool)
    (s t : YesMetaZFC.SetTheory.Internal.Wt_term_m (Fin d)
      (YesMetaZFC.SetTheory.Internal.St_label_m I ω T)),
    let atom : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 2 :=
      if member then .mem (.bound 0) (.bound 1)
      else YesMetaZFC.SetTheory.Internal.st_eq_m (.bound 0) (.bound 1)
    let values : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 (d + 1) :=
      YesMetaZFC.SetTheory.Internal.bl_term_formula_m I atom (Fin.cases s (fun _ => t))
    let φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 d :=
      .existsE (.conj (YesMetaZFC.SetTheory.Internal.source_core_l
        (YesMetaZFC.SetTheory.Definitional.Project.Formula.isEmpty .newest))
        (YesMetaZFC.SetTheory.Internal.st_apply_m values
          (fun i => (.bound i : YesMetaZFC.SetTheory.Definitional.Project.Term d).weaken) .newest))
    φ.FreeClosed ∧
      ∀ {c X R B C S Dw K H D G a l F r n q b e : M.Domain}
        {hn : Nonempty {x : M.Domain // M.mem x X}}
        (tableSpec : M.IsSetRelation I G ∧ ∀ p m, entry p m G ↔
          M.mem m ω ∧ ∃ l₀ F₀ r₀ q₀ b₀ : M.Domain,
            YesMetaZFC.SetTheory.Internal.Sformula_d I ω p l₀ F₀ r₀ ∧
            YesMetaZFC.SetTheory.Internal.Sbound_d I F₀ m ∧
            YesMetaZFC.SetTheory.Internal.Sc_num_d I ω p q₀ ∧
            YesMetaZFC.SetTheory.Oc_pair_d I q₀ m b₀ ∧ M.mem b₀ D)
        (code : YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H D)
        (hw : M.IsOmega ω) (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
        (tr : M.TransitiveSet X) (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T Dw K)
        (empty : ∀ x, ¬ M.mem x B) (sub : M.MemberSubset H X)
        (ind : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B B H)
        {v : Fin d → M.Domain}
        (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l X hn) d)
        (ha : YesMetaZFC.SetTheory.Internal.Sformula_d I ω a l F r)
        (compile : YesMetaZFC.SetTheory.Internal.Scompile_d I ω l F r v φ)
        (nw : M.mem n ω) (bound : YesMetaZFC.SetTheory.Internal.Sbound_d I F n)
        (num : YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a q)
        (bit : YesMetaZFC.SetTheory.Oc_pair_d I q n b)
        (tuple : YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M) n H e)
        (inc : M.IsIncreasingOrdinalSequence I e n)
        (read : ∀ i, entry (v i) (ρ.bound i).val e)
        {x y : {x : M.Domain // M.mem x X}}
        (sx : YesMetaZFC.SetTheory.Internal.Wt_eval_d I K (fun j => (ρ.bound j).val)
          (YesMetaZFC.SetTheory.Internal.St_realize_m I s) x.val)
        (ty : YesMetaZFC.SetTheory.Internal.Wt_eval_d I K (fun j => (ρ.bound j).val)
          (YesMetaZFC.SetTheory.Internal.St_realize_m I t) y.val),
        (entry a n G ↔ M.mem b D) ∧
        (entry a n G ↔ if member then M.PairMember I x.val y.val R else x.val = y.val) := by
  intro M Z
  dsimp only
  intro ω T d member s t
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  change (YesMetaZFC.SetTheory.InnerModel.sharp_term_query_m I member s t).FreeClosed ∧ _
  constructor
  · exact YesMetaZFC.SetTheory.InnerModel.sharp_term_query_closed_l I member s t
  · intro c X R B C S Dw K H D G a l F r n q b e hn
    intro tableSpec code hw src tr weak empty sub ind v ρ ha compile nw bound num bit tuple inc read x y sx ty
    have table : YesMetaZFC.SetTheory.InnerModel.Sharp_query_table_d I ω D G :=
      ⟨tableSpec.1, tableSpec.2⟩
    exact ⟨YesMetaZFC.SetTheory.InnerModel.Sharp_query_table_d.read_l Z table ha nw bound num bit,
      YesMetaZFC.SetTheory.InnerModel.Sharp_query_table_d.term_atom_on_tuple_l Z table code hw
        src tr weak empty sub ind ρ member s t ha compile nw bound num bit tuple inc read sx ty⟩
