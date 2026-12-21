import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalUltrapowerCollapse
import Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal.InternalCode
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.RankCriticalReal
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CanonicalCriticalReal
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CommonDomain
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CommonOrbitTruth
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CommonDomainCode
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.DiagonalOrbitSource
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.NormalMeasureCode
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.OrdinalCodeRelation
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.OrdinalCodeImage
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.OrdinalCodeAgreement

theorem Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let H := YesMetaZFC.SetTheory.InnerModel.hod_model_l Z
  ∀ {ω κ U : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U)
    (wf : WellFounded M.mem)
    (bounded : ∀ a : Nat → M.Domain, (∀ n, M.IsOrdinal (a n)) →
      ∃ δ, M.IsOrdinal δ ∧ ∀ n, M.mem (a n) δ),
    let Q := YesMetaZFC.SetTheory.LargeCardinal.nu_structure_l I measure.ultra.1 Z
    let W := YesMetaZFC.SetTheory.ZFC.models_zf_l
      (YesMetaZFC.SetTheory.LargeCardinal.nu_models_zfc_l C measure.ultra)
    let HN := YesMetaZFC.SetTheory.InnerModel.hod_model_l W
    ∀ (agreeOrd : ∀ α : Q.Domain, Q.IsOrdinal α → ∀ β : M.Domain,
        YesMetaZFC.SetTheory.LargeCardinal.Nu_collapse_value_d Z measure.ultra α β →
        ∀ B : M.Domain, M.MemberSubset B β →
          (YesMetaZFC.SetTheory.InnerModel.Od_d (M := M) B ↔
            ∃ A : Q.Domain, YesMetaZFC.SetTheory.InnerModel.Od_d (M := Q) A ∧
              YesMetaZFC.SetTheory.LargeCardinal.Nu_collapse_value_d Z measure.ultra A B)),
      let truth := fun (T : YesMetaZFC.SetTheory.Structure) (t : Nat → T.Domain)
          (xs : List Nat) (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 xs.length)
          (offset : Nat) =>
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
          (⟨fun z => t (xs.get z + offset), fun _ => t 0⟩ : YesMetaZFC.SetTheory.Env T xs.length) φ
      let read := fun (A : YesMetaZFC.SetTheory.Structure) (ZA : A.Models YesMetaZFC.SetTheory.ZF)
          (Ω E : A.Domain) (t : Nat → (YesMetaZFC.SetTheory.InnerModel.hod_model_l ZA).Domain) =>
        let J := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP ZA)
        let native := fun (xs : List Nat)
            (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 xs.length) (b : A.Domain) =>
          ∃ (d : Nat) (below : ∀ z : Fin xs.length, xs.get z < d),
            ∃ a n F k, ∃ v : Fin d → A.Domain,
              YesMetaZFC.SetTheory.Internal.Sformula_d J Ω a n F k ∧
              (∀ z, YesMetaZFC.SetTheory.Internal.Num_d z.val (v z)) ∧
              YesMetaZFC.SetTheory.Internal.Scompile_d J Ω n F k v
                (φ.bind (fun z => .bound ⟨xs.get z, below z⟩)) ∧
              YesMetaZFC.SetTheory.Internal.Sc_num_d J Ω a b
        let decoded := fun (xs : List Nat)
            (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 xs.length) (b : A.Domain) =>
          (∃ a, YesMetaZFC.SetTheory.Internal.Sc_num_d J Ω a b) ∧
            ∀ {X G c R : A.Domain} {ne : Nonempty {x : A.Domain // A.mem x X}},
              let T := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ne
              A.TransitiveSet X → ∀ v : Nat → T.Domain,
                A.IsSetFunctionFromTo J G Ω X →
                (∀ n a, YesMetaZFC.SetTheory.Internal.Num_d n a →
                  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (v n).val G) →
                YesMetaZFC.SetTheory.Internal.Smem_d J c X R →
                (YesMetaZFC.SetTheory.Internal.Sc_sat_d J Ω c b G ↔ truth T v xs φ 0)
        let L := YesMetaZFC.SetTheory.InnerModel.hod_model_l ZA
        A.MemberSubset E Ω ∧
          (∀ (xs : List Nat) (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 xs.length),
            φ.FreeClosed → ∃ b, A.mem b Ω ∧ native xs φ b) ∧
          (∀ (xs : List Nat) (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 xs.length),
            φ.FreeClosed → ∀ b, native xs φ b → ∀ offset, A.mem b E ↔ truth L t xs φ offset) ∧
          ∀ b, A.mem b E ↔ ∃ (xs : List Nat)
            (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 xs.length),
              φ.FreeClosed ∧ decoded xs φ b ∧ truth L t xs φ 0
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain)
          (r : H.Domain → HN.Domain) (k : HN.Domain → H.Domain)
          (s : Nat → H.Domain) (α V X F G D : M.Domain),
        YesMetaZFC.SetTheory.Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q x, M.mem x (i q) ↔ ∃ p, Q.mem p q ∧ i p = x) ∧
        (∀ q, YesMetaZFC.SetTheory.LargeCardinal.Nu_collapse_value_d Z measure.ultra q (i q)) ∧
        YesMetaZFC.SetTheory.Pe_d (M := H) (N := HN) r ∧
        YesMetaZFC.SetTheory.Pe_d (M := HN) (N := H) k ∧
        Function.Injective k ∧ Function.Surjective k ∧
        (∀ x, (r x).val = f x.val) ∧ (∀ x, (k x).val = i x.val) ∧
        YesMetaZFC.SetTheory.Pe_d (M := H) (N := H) (k ∘ r) ∧ Function.Injective (k ∘ r) ∧
        (∀ x : H.Domain, (k (r x)).val = i (f x.val)) ∧ M.mem κ (i (f κ)) ∧
        YesMetaZFC.SetTheory.V_d I α V ∧ M.IsLimitOrdinal α ∧ M.mem κ X ∧
        (∀ x, M.mem x X ↔ M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Hod_d (M := M) x) ∧
        M.IsSetFunctionFromTo I F X X ∧
        (∀ x y, M.PairMember I x y F ↔ M.mem x X ∧ M.mem y X ∧ y = i (f x)) ∧
        (s 0).val = κ ∧ (∀ x : H.Domain, M.mem x.val (s 0).val → k (r x) = x) ∧
        (∀ n, M.IsOrdinal (s n).val) ∧ (∀ n, s (n + 1) = k (r (s n))) ∧
        (∀ m n, m < n → M.mem (s m).val (s n).val) ∧
        M.IsSetFunctionFromTo I G ω X ∧ (∀ n, M.mem (s n).val X) ∧
        (∀ n a, YesMetaZFC.SetTheory.Internal.Num_d n a →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (s n).val G) ∧
        Q.IsSetFunctionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
          (YesMetaZFC.SetTheory.ZF.modelsKP W)) (f G) (f ω) (f X) ∧
        (∀ n a, YesMetaZFC.SetTheory.Internal.Num_d n a →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a (r (s n)).val (f G)) ∧
        Q.IsOmega (f ω) ∧ i (f D) = D ∧ read M Z ω D s ∧ read Q W (f ω) (f D) (r ∘ s) ∧
        ∃ (Y c R : M.Domain), M.TransitiveSet Y ∧ M.IsSetFunctionFromTo I G ω Y ∧
          YesMetaZFC.SetTheory.Internal.Smem_d I c Y R ∧
          ∀ b : M.Domain,
            (M.mem b D ↔ M.mem b ω ∧ YesMetaZFC.SetTheory.Internal.Sc_sat_d I ω c b G) ∧
            (Q.mem (f b) (f D) ↔ M.mem b ω ∧ YesMetaZFC.SetTheory.Internal.Sc_sat_d I ω c b G) := by
  intro M C
  dsimp only
  intro ω κ U hw wκ hκ measure wf bounded agreeOrd
  obtain ⟨i, f, r, k, s, α, V, X, F, G, D, elem, inj, full, value, common, hodElem,
      hodInj, same, moved, cut, seed, graph, inside, src, imageGraph, imageRows,
      imageOmega, imageReal, targetRead, targetCanonical⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp4HOD_normal_measure_code_l C hw wκ hκ measure wf bounded agreeOrd
  obtain ⟨srcSub, srcExists, srcBits⟩ := src.read
  obtain ⟨tgtSub, tgtExists, tgtBits⟩ := targetRead
  refine ⟨i, f, r, k, s, α, V, X, F, G, D, elem, inj, full, value,
    common.restrictElementary, common.identifyElementary, common.identifyBijective.1,
    common.identifyBijective.2, common.restrictValue, common.identifyValue,
    hodElem, hodInj, same, moved, cut.rank, cut.limit, cut.seed, cut.cut, cut.fn, cut.exactGraph,
    seed, src.fixed, src.ordinal, src.next, src.increasing, graph, inside, src.orbit,
    imageGraph, imageRows, imageOmega, imageReal,
    ⟨srcSub, ?_, ?_, ?_⟩, ⟨tgtSub, ?_, ?_, ?_⟩, ?_⟩
  · intro xs φ hφ
    exact srcExists ⟨xs, φ, hφ⟩
  · intro xs φ hφ b code offset
    exact (srcBits ⟨xs, φ, hφ⟩ b code).2 offset
  · intro b
    constructor
    · intro hb
      obtain ⟨q, code, holds⟩ := (src.canonical b).mp hb
      exact ⟨q.indices, q.formula, q.closed, code, holds⟩
    · rintro ⟨xs, φ, hφ, code, holds⟩
      exact (src.canonical b).mpr ⟨⟨xs, φ, hφ⟩, code, holds⟩
  · intro xs φ hφ
    exact tgtExists ⟨xs, φ, hφ⟩
  · intro xs φ hφ b code offset
    exact (tgtBits ⟨xs, φ, hφ⟩ b code).2 offset
  · intro b
    constructor
    · intro hb
      obtain ⟨q, code, holds⟩ := (targetCanonical b).mp hb
      exact ⟨q.indices, q.formula, q.closed, code, holds⟩
    · rintro ⟨xs, φ, hφ, code, holds⟩
      exact (targetCanonical b).mpr ⟨⟨xs, φ, hφ⟩, code, holds⟩
  · let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    obtain ⟨_, B, rankB, _, inB, _, reflectB⟩ :=
      YesMetaZFC.SetTheory.InnerModel.hod_background_rank_reflection_l Z wf bounded G
    obtain ⟨Y, transY, _, graphY, insideY, reflectY⟩ :=
      YesMetaZFC.SetTheory.InnerModel.hod_graph_parameter_reflection_l Z hw wf s graph src.orbit
        (YesMetaZFC.SetTheory.v_transitive_l I rankB) inB
        (YesMetaZFC.SetTheory.InnerModel.HodGraphParameterReflects_d.of_elementary_l reflectB)
    let ne : Nonempty {x : M.Domain // M.mem x Y} := ⟨⟨(s 0).val, insideY 0⟩⟩
    let t (n : Nat) : (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne).Domain :=
      ⟨(s n).val, insideY n⟩
    have rows (n : Nat) (b : M.Domain) (hb : YesMetaZFC.SetTheory.Internal.Num_d n b) :
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b (t n).val G := src.orbit n b hb
    obtain ⟨c, R, structureCode, members⟩ :=
      YesMetaZFC.SetTheory.Internal.smdl_membership_l I Z (X := Y) ⟨(s 0).val, insideY 0⟩
    have source : YesMetaZFC.SetTheory.Internal.Smem_d I c Y R := ⟨structureCode, members⟩
    have replay (b : M.Domain) :
        M.mem b D ↔ M.mem b ω ∧ YesMetaZFC.SetTheory.Internal.Sc_sat_d I ω c b G := by
      constructor
      · intro hb
        obtain ⟨q, code, holds⟩ := (src.canonical b).mp hb
        have localRead := code.2 transY t graphY rows source
        exact ⟨srcSub b hb, localRead.mpr ((reflectY q).mpr holds)⟩
      · rintro ⟨_, sat⟩
        have number : ∃ a, YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a b := by
          obtain ⟨a, enc, _⟩ := sat
          exact ⟨a, enc⟩
        obtain ⟨a, enc⟩ := number
        obtain ⟨q, code⟩ :=
          YesMetaZFC.SetTheory.InnerModel.HodCriticalDecodedCode_d.of_decode_l Z hw wf enc
        have localRead := code.2 transY t graphY rows source
        exact (src.canonical b).mpr ⟨q, code, (reflectY q).mp (localRead.mp sat)⟩
    refine ⟨Y, c, R, transY, graphY, source, fun b => ⟨replay b, ?_⟩⟩
    exact (YesMetaZFC.SetTheory.InnerModel.hod_background_elementary_mem_l elem b D).symm.trans (replay b)
