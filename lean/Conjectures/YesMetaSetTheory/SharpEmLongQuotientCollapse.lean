import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintInternalCollapse
import Conjectures.YesMetaSetTheory.SharpEmLongQuotientCollapse.BlueprintLongSetCollapse

theorem Conjectures.YesMetaSetTheory.SharpEmLongQuotientCollapse :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω θ κ α B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain},
    let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
    let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
    ∀ (hw : M.IsOmega ω) (wf : WellFounded M.mem)
      (card : M.IsCardinal I θ) (above : M.mem ω θ)
      (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
      (en : M.IsSetFunctionFromTo I E θ H) (inc : M.IsIncreasingOrdinalSequence I E θ)
      (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (tr : M.TransitiveSet X)
      (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T D K)
      (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
      (family : YesMetaZFC.SetTheory.Internal.Mc_family_d Kp ω κ c X B B Cf Q S₀ P Tf J A Ff)
      (bp : YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B B H J Δ)
      (ind : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B B H)
      (qM : YesMetaZFC.SetTheory.Internal.Bl_model_m
        (YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω B α T Δ))
      (ext : YesMetaZFC.SetTheory.Extensional qM.model),
      ∃ o p B₀ A W F eqs classes rel U q f g,
        (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
        YesMetaZFC.SetTheory.Internal.Ep_alphabet_d α B₀ A o p ∧
        YesMetaZFC.SetTheory.Fseq_space_d I ω A W ∧ M.IsCartesianProduct I F T W ∧
        YesMetaZFC.SetTheory.Internal.Qt_map_d F eqs q classes ∧
        (M.TransitiveSet U ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d classes U f ∧
          (∀ x, M.mem x U → ∃ a, M.mem a classes ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x f) ∧
          (∀ a, M.mem a classes → ∀ b, M.mem b classes → ∀ x, M.mem x U →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x f →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b x f → a = b) ∧
          (∀ a, M.mem a classes → ∀ b, M.mem b classes →
            ∀ x, M.mem x U → ∀ y, M.mem y U →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x f →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b y f →
            (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b rel ↔ M.mem x y))) ∧
        YesMetaZFC.SetTheory.InnerModel.Fn0_d F U g ∧
        (∀ a x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x g ↔
          ∃ d, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a d q ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d d x f) ∧
        ∃ nu : Nonempty {x // M.mem x U},
        ∃ j : qM.model.Domain → (YesMetaZFC.SetTheory.InnerModel.rt_model_l U nu).Domain,
          (Function.Injective j ∧ Function.Surjective j) ∧
          (∀ x y, qM.model.mem x y ↔ (YesMetaZFC.SetTheory.InnerModel.rt_model_l U nu).mem (j x) (j y)) ∧
          ∀ a l w s, M.mem a F → YesMetaZFC.SetTheory.KPair_d M a l w →
            YesMetaZFC.SetTheory.Internal.Bl_code_d Z o p l w s →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (j (qM.term s)).val g := by
  exact fun {M} ZC {ω θ κ α B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff}
      hw wf card above ord oa en inc src tr weak BX HX cap family bp ind qM ext => by
    obtain ⟨o, p, B₀, A', W, F, eqs, classes, rel, U, q, f, g, tag, alphabet, words,
        product, quotient, collapse, rest⟩ :=
      YesMetaZFC.SetTheory.Internal.Bl_model_m.long_internal_collapse_l ZC hw wf card above ord oa en inc src tr weak BX HX cap family bp ind qM ext
    exact ⟨o, p, B₀, A', W, F, eqs, classes, rel, U, q, f, g, tag, alphabet, words,
      product, quotient, ⟨collapse.transitive, collapse.function, collapse.onto,
        collapse.injective, collapse.member⟩, rest⟩
