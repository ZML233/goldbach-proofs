import Conjectures.YesMetaSetTheory.SharpRelativeCodeLongRealization.SeedCodeLongRealization
import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.CofinalOrdinalGraphs
import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeSuccessorLayer
import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeClassShift

theorem Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let Name := fun U : M.Domain => {x : M.Domain // M.mem x U}
  ∀ {ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal I θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ)
    (en : M.IsSetFunctionFromTo I E θ H) (inc : M.IsIncreasingOrdinalSequence I E θ)
    (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (tr : M.TransitiveSet X)
    (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T D L) (BX : M.MemberSubset B X)
    (family : YesMetaZFC.SetTheory.Internal.Mc_family_d K ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (power : M.IsPowerSetOf W ω) (graph : M.IsSetFunctionFromTo I G Qf W)
    (read : YesMetaZFC.SetTheory.InnerModel.SharpSeedCodeReads_d I ω c X B B H J G)
    (shape : ∀ p U v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U G → M.mem v U →
      ∃ j f n q, M.mem j J ∧ YesMetaZFC.SetTheory.Internal.Mc_task_d I j f n p ∧
        YesMetaZFC.SetTheory.Internal.Sc_num_d I ω f q ∧ YesMetaZFC.SetTheory.Oc_pair_d I q n v)
    (witness : YesMetaZFC.SetTheory.Internal.Bl_witness_d
      (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) src.1.2.1))
    (sourceHeight : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (sourceLayer : YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d seedSet κ X)
    {nx : Nonempty (Name X)} (sourceZF : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Models YesMetaZFC.SetTheory.ZF)
    (transSeed : M.TransitiveSet seedSet)
    (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ V) (hH : M.mem H V),
  let N := YesMetaZFC.SetTheory.InnerModel.Relative.la_model_l seedSet (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let Index := {α : M.Domain // M.IsUncountableCardinal I ω α}
  ∃ Δ,
    (∀ a, M.mem a Δ ↔ M.mem a J ∧ YesMetaZFC.SetTheory.InnerModel.Sharp_seed_task_bit_d I ω G a) ∧
    (∀ p U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U G →
      YesMetaZFC.SetTheory.InnerModel.Sharp_seed_code_d I ω Δ p U) ∧
    (∀ {α : M.Domain} (oa : M.IsOrdinal α) (nonempty : Nonempty (Name α))
      (next : Name α → Name α) (nextSpec : ∀ i, M.SuccessorOf (next i).val i.val)
      (grows : ∀ i j, M.mem i.val j.val → M.mem (next i).val (next j).val),
      ∃ U δ g,
        YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedLayerMap_d Z seedSet U U δ g ∧
        ∃ qM : YesMetaZFC.SetTheory.Internal.Bl_model_m (YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω B α T Δ),
        ∃ nu : Nonempty (Name U),
        let A := YesMetaZFC.SetTheory.InnerModel.rt_model_l U nu
        ∃ k : qM.model.Domain → A.Domain, ∃ j : A.Domain → A.Domain,
          Function.Injective k ∧ Function.Surjective k ∧
          YesMetaZFC.SetTheory.Pe_d (M := qM.model) (N := A) k ∧
          YesMetaZFC.SetTheory.Pe_d (M := A) (N := A) j ∧
          (∀ t, j (k (qM.term t)) = k (qM.term (YesMetaZFC.SetTheory.Internal.bl_rename_m Z next t))) ∧
          (∀ x, ∀ hx : x = seedSet ∨ M.mem x seedSet,
            (k (qM.term (.gen (.inl ⟨x, seed x hx⟩)))).val = x) ∧
          (∀ x y : A.Domain, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y.val g ↔ j x = y) ∧
          ∃ o p B₀ A₀ words F eqs classes rel q f v,
            (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
            YesMetaZFC.SetTheory.Internal.Ep_alphabet_d α B₀ A₀ o p ∧
            YesMetaZFC.SetTheory.Fseq_space_d I ω A₀ words ∧ M.IsCartesianProduct I F T words ∧
            YesMetaZFC.SetTheory.Internal.Qt_map_d F eqs q classes ∧
            YesMetaZFC.SetTheory.Wc_iso_d classes rel U f ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d F U v ∧
            (∀ a x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x v ↔
              ∃ d, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a d q ∧
                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d d x f) ∧
            ∀ a l w t, M.mem a F → YesMetaZFC.SetTheory.KPair_d M a l w →
              YesMetaZFC.SetTheory.Internal.Bl_row_read_d Z ω c X B α T L H o p l w t →
              YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (k (qM.term t)).val v) ∧
    ∃ U δ g : Index → M.Domain,
      (∀ i, YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedLayerMap_d Z seedSet (U i) (U i) (δ i) (g i)) ∧
      (∀ i, M.MemberSubset i.val (U i)) ∧
      (∀ i : Index,
        ∃ qM : YesMetaZFC.SetTheory.Internal.Bl_model_m (YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω B i.val T Δ),
        ∃ nu : Nonempty (Name (U i)),
        ∃ k : qM.model.Domain → (YesMetaZFC.SetTheory.InnerModel.rt_model_l (U i) nu).Domain,
        ∃ next : Name i.val → Name i.val,
        ∃ shift : qM.model.Domain → qM.model.Domain,
          Function.Surjective k ∧ (∀ x y, qM.model.mem x y ↔ M.mem (k x).val (k y).val) ∧
          (∀ a, M.SuccessorOf (next a).val a.val) ∧
          YesMetaZFC.SetTheory.Pe_d (M := qM.model) (N := qM.model) shift ∧
          (∀ t, shift (qM.term t) = qM.term (YesMetaZFC.SetTheory.Internal.bl_rename_m Z next t)) ∧
          (∀ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (k x).val (k (shift x)).val (g i)) ∧
          (∀ a, M.mem a (U i) → M.IsOrdinal a →
            ∃ b : Name i.val, M.mem a (k (qM.term (.gen (.inr b)))).val) ∧
          ∀ (b : Name i.val), M.IsLimitOrdinal b.val → ∀ t : YesMetaZFC.SetTheory.Internal.Bp_term_m I ω B i.val T,
            qM.model.mem (qM.term t) (qM.term (.gen (.inr b))) →
            ∃ s, YesMetaZFC.SetTheory.Internal.Bp_supported_d I b.val s ∧ qM.term s = qM.term t) ∧
      (∀ i j a b c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b (g i) →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c (g j) → b = c) ∧
      ∃ j : N.Domain → N.Domain, YesMetaZFC.SetTheory.Pe_d (M := N) (N := N) j ∧
        (∀ x y : N.Domain, j x = y ↔ ∃ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y.val (g i)) ∧
        (∀ x : N.Domain, x.val = seedSet ∨ M.mem x.val seedSet → j x = x) ∧
        ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  intro M ZC Z K I Name
  intro ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V
    hw wf card above ord en inc src tr weak BX family power graph read shape witness
    sourceHeight sourceLayer nx sourceZF transSeed seed measure hH N Index
  obtain ⟨Δ, bits, code, stages, j, elementary, union, fixed, moved⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_seed_measured_code_full_shift_l ZC hw wf
      card above ord en inc src tr weak BX family power graph read shape witness sourceHeight
      sourceLayer sourceZF transSeed seed measure hH
  refine ⟨Δ, bits, code, ?_, (fun i => (stages i).U), (fun i => (stages i).height),
    (fun i => (stages i).graph), (fun i => (stages i).layer), (fun i => (stages i).covers),
    ?_, ?_, j, elementary, union, fixed, moved⟩
  · intro α oa nonempty next nextSpec grows
    have cap : M.MemberSubset H κ := measure.ultra.1.1 H hH
    have κX : M.MemberSubset κ X := fun x hx => ((sourceHeight x).mp hx).1
    have HX : M.MemberSubset H X := fun x hx => κX x (cap x hx)
    have standard := (YesMetaZFC.SetTheory.Internal.std_omega_acc_iff_l K hw).mp (wf.apply ω)
    obtain ⟨Δ', U, δ, g, _, _, bits', _, layer, _, _, _, _, _,
      qM, nu, k, j₀, ki, ks, ke, je, action, literal, graphRead, _, _, _, _,
      o, p, B₀, A₀, words, F, eqs, classes, rel, q, f, v,
      actualBase, alphabet, seqs, terms, quotient, iso, values, edge, rows⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp_seed_code_successor_layer_l ZC hw standard wf card above ord
        oa nonempty en inc src tr weak BX κX HX cap family power graph read shape witness
        sourceHeight sourceLayer sourceZF transSeed seed next nextSpec grows
    have same : Δ' = Δ := Z.1.eq_of_same_members Δ' Δ (fun a => (bits' a).trans (bits a).symm)
    subst Δ'
    exact ⟨U, δ, g, layer, qM, nu, k, j₀, ki, ks, ke, je, action, literal, graphRead,
      o, p, B₀, A₀, words, F, eqs, classes, rel, q, f, v, actualBase, alphabet, seqs, terms,
      quotient, iso, values, edge, rows⟩
  · intro i
    let stage := stages i
    exact ⟨stage.quotient, stage.nonempty, stage.collapse, stage.next, stage.shift,
      stage.onto, stage.member, stage.nextSpec, stage.elementary, stage.action, stage.graphRead,
      stage.generatorCofinal, stage.shorten⟩
  · intro i t a b c ab ac
    have into (i₀ : Index) (x : M.Domain) (hx : M.mem x (stages i₀).U) :
        YesMetaZFC.SetTheory.InnerModel.Relative.La_d seedSet x :=
      ⟨(stages i₀).height, (stages i₀).U, ⟨(stages i₀).layer.height, (stages i₀).layer.level⟩, hx⟩
    let aN : N.Domain := ⟨a, into i a ((stages i).layer.graph.input_mem_of_pairMember ab)⟩
    let bN : N.Domain := ⟨b, into i b ((stages i).layer.graph.output_mem_of_pairMember ab)⟩
    let cN : N.Domain := ⟨c, into t c ((stages t).layer.graph.output_mem_of_pairMember ac)⟩
    have jb : j aN = bN := (union aN bN).mpr ⟨i, ab⟩
    have jc : j aN = cN := (union aN cN).mpr ⟨t, ac⟩
    exact congrArg Subtype.val (jb.symm.trans jc)
