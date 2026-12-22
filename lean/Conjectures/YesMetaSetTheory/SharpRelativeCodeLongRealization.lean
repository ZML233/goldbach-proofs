import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintStretchMap
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintLongDecode
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.BlueprintLongSetCollapse
import Conjectures.YesMetaSetTheory.SharpRelativeCodeLongRealization.SeedCodeBlueprintInverse
import Conjectures.YesMetaSetTheory.SharpRelativeCodeLongRealization.SeedCodeLongRealization

theorem Conjectures.YesMetaSetTheory.SharpRelativeCodeLongRealization :
  ∀ {M : YesMetaZFC.SetTheory.Structure},
  let pair := fun (Z : M.Models YesMetaZFC.SetTheory.ZF) =>
    YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let reads := fun (Z : M.Models YesMetaZFC.SetTheory.ZF) (ω c X B a H J G : M.Domain) =>
    let I := pair Z
    ∀ j f n p q v U s, M.mem j J → YesMetaZFC.SetTheory.Internal.Mc_task_d I j f n p →
      YesMetaZFC.SetTheory.Internal.Sc_num_d I ω f q → YesMetaZFC.SetTheory.Oc_pair_d I q n v →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U G →
      YesMetaZFC.SetTheory.InnerModel.Fn0_d n H s → M.IsIncreasingOrdinalSequence I s n →
      (M.mem v U ↔ YesMetaZFC.SetTheory.Internal.Mc_truth_d I ω c X B a n f p s)
  let bit := fun (Z : M.Models YesMetaZFC.SetTheory.ZF) (ω G j : M.Domain) =>
    let I := pair Z
    ∃ a n p q v U, YesMetaZFC.SetTheory.Internal.Mc_task_d I j a n p ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U G ∧
      YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a q ∧ YesMetaZFC.SetTheory.Oc_pair_d I q n v ∧ M.mem v U
  let Name := fun X : M.Domain => {x : M.Domain // M.mem x X}
  (∀ (Z : M.Models YesMetaZFC.SetTheory.ZF),
    let I := pair Z
    ∀ {ω κ c X B a H J C Q S P T A F W G θ E : M.Domain},
      M.IsOmega ω →
      YesMetaZFC.SetTheory.Internal.Mc_family_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω κ c X B a C Q S P T J A F →
      M.IsSetFunctionFromTo I G Q W → reads Z ω c X B a H J G → M.MemberSubset ω θ →
      M.IsSetFunctionFromTo I E θ H → M.IsIncreasingOrdinalSequence I E θ →
      ∃ Δ, (∀ j, M.mem j Δ ↔ M.mem j J ∧ bit Z ω G j) ∧
        YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B a H J Δ ∧
        YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B a H) ∧
  (∀ (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
    let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
    let I := pair Z
    ∀ {ω θ κ α B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet : M.Domain}
      (hw : M.IsOmega ω) (wf : WellFounded M.mem)
      (card : M.IsCardinal I θ) (above : M.mem ω θ)
      (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
      (en : M.IsSetFunctionFromTo I E θ H) (inc : M.IsIncreasingOrdinalSequence I E θ)
      (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (tr : M.TransitiveSet X)
      (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T D L)
      (BX : M.MemberSubset B X) (κX : M.MemberSubset κ X) (HX : M.MemberSubset H X)
      (cap : M.MemberSubset H κ)
      (family : YesMetaZFC.SetTheory.Internal.Mc_family_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω κ c X B B Cf Qf S₀ P Tf J A Ff)
      (power : M.IsPowerSetOf W ω) (graph : M.IsSetFunctionFromTo I G Qf W)
      (read : reads Z ω c X B B H J G)
      (shape : ∀ p U v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U G → M.mem v U →
        ∃ j f n q, M.mem j J ∧ YesMetaZFC.SetTheory.Internal.Mc_task_d I j f n p ∧
          YesMetaZFC.SetTheory.Internal.Sc_num_d I ω f q ∧ YesMetaZFC.SetTheory.Oc_pair_d I q n v)
      (witness : YesMetaZFC.SetTheory.Internal.Bl_witness_d
        (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) src.1.2.1))
      (transSeed : M.TransitiveSet seedSet)
      (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
      (h : Name α → Name α)
      (grows : ∀ i j, M.mem i.val j.val → M.mem (h i).val (h j).val),
      ∃ Δ U,
        (∀ j, M.mem j Δ ↔ M.mem j J ∧ bit Z ω G j) ∧
        (∀ p V, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p V G →
          YesMetaZFC.SetTheory.InnerModel.Sharp_seed_code_d I ω Δ p V) ∧
        M.TransitiveSet U ∧
        ∃ qM : YesMetaZFC.SetTheory.Internal.Bl_model_m (YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω B α T Δ),
        ∃ nu : Nonempty (Name U),
        let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l U nu
        ∃ k : qM.model.Domain → N.Domain,
        ∃ j : N.Domain → N.Domain,
          Function.Injective k ∧ Function.Surjective k ∧
          YesMetaZFC.SetTheory.Pe_d (M := qM.model) (N := N) k ∧
          YesMetaZFC.SetTheory.Pe_d (M := N) (N := N) j ∧
          (∀ t, j (k (qM.term t)) = k (qM.term (YesMetaZFC.SetTheory.Internal.bl_rename_m Z h t))) ∧
          (∀ x, ∀ hx : x = seedSet ∨ M.mem x seedSet,
            (k (qM.term (.gen (.inl ⟨x, seed x hx⟩)))).val = x) ∧
          (∀ b : Name B, j (k (qM.term (.gen (.inl b)))) = k (qM.term (.gen (.inl b)))) ∧
          (∀ x : N.Domain, M.mem x.val seedSet ↔ M.mem (j x).val seedSet) ∧
          (∀ i t : Name α, M.mem i.val t.val →
            M.mem (k (qM.term (.gen (.inr i)))).val (k (qM.term (.gen (.inr t)))).val) ∧
          (∀ i : Name α, M.mem i.val (h i).val →
            M.mem (k (qM.term (.gen (.inr i)))).val (j (k (qM.term (.gen (.inr i))))).val) ∧
          ∃ o p B₀ A₀ words F eqs classes rel q f g,
            (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
            YesMetaZFC.SetTheory.Internal.Ep_alphabet_d α B₀ A₀ o p ∧
            YesMetaZFC.SetTheory.Fseq_space_d I ω A₀ words ∧ M.IsCartesianProduct I F T words ∧
            YesMetaZFC.SetTheory.Internal.Qt_map_d F eqs q classes ∧
            YesMetaZFC.SetTheory.Wc_iso_d classes rel U f ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d F U g ∧
            (∀ a x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x g ↔
              ∃ d, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a d q ∧
                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d d x f) ∧
            ∀ a l w s, M.mem a F → YesMetaZFC.SetTheory.KPair_d M a l w →
              YesMetaZFC.SetTheory.Internal.Bl_row_read_d Z ω c X B α T L H o p l w s →
              YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (k (qM.term s)).val g) := by
  intro M
  dsimp only
  constructor
  · intro Z
    intro ω κ c X B a H J C Q S P T A F W G θ E hw family graph read cover en inc
    exact YesMetaZFC.SetTheory.InnerModel.sharp_seed_blueprint_of_code_graph_l Z hw family graph read cover en inc
  · intro ZC
    intro ω θ κ α B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet
      hw wf card above ord oa en inc src tr weak BX κX HX cap family power graph read shape witness transSeed seed h grows
    exact YesMetaZFC.SetTheory.InnerModel.sharp_seed_code_long_realization_l ZC hw wf card above ord oa en inc
      src tr weak BX κX HX cap family power graph read shape witness transSeed seed h grows
