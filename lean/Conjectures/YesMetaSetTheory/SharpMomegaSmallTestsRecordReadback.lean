import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn.ActiveHullRecordTable
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.PrefixOrdinalInjection
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ActiveHullWeakTraceSmallTests
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ActiveHullWeakTraceIndex
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ActiveHullWeakTrace
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ActiveHullWeakTraceRecord

theorem Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω E P B α β μ X Y j κ k K R L S₀ F zero one A C base
      U D e S u a i s x c Q n P₀ r : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E α X)
    (target : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E β Y)
    (sourceCode : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
    (acceptable : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp E β)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ h, M.mem h Y → ¬ M.IsSetInjectionFromTo I h μ θ)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X P Y B j)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X j κ k)
    (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I j κ L S₀ F)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (active : YesMetaZFC.SetTheory.InnerModel.Momega_active_predicate_d X E F zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X) (oL : M.IsOrdinal L)
    (cX : M.mem C X) (baseC : M.mem base C)
    (testSmall : (∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f C κ) ∨
      YesMetaZFC.SetTheory.Finite_d I ω C)
    (uX : M.mem U X) (tu : M.TransitiveSet U)
    (cut : YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A U D)
    (localShape : YesMetaZFC.SetTheory.Internal.Spred_d I e U D S)
    (aX : M.mem a X) (uu : M.mem u U) (iw : M.mem i ω) (xu : M.mem x U)
    (localTrue : YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω e U u a i s x)
    (tests : ∀ p b T q H, M.mem p U → YesMetaZFC.SetTheory.KPair_d M p one q →
      YesMetaZFC.SetTheory.KPair_d M q b T →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b H F → M.mem T H → M.mem T C)
    (hs : YesMetaZFC.SetTheory.Internal.Spred_d I c X A Q)
    (ha : YesMetaZFC.SetTheory.Internal.Ss1_formula_d I ω a n P₀ r),
    ∃ w, M.mem w X ∧
      (∃ v : Fin 5 → M.Domain,
        YesMetaZFC.SetTheory.InnerModel.Momega_witness_record_d Kp A u a i s w v ∧ v 0 = x ∧
        (∀ q, M.mem (v q) X) ∧
        ∀ v' : Fin 5 → M.Domain,
          YesMetaZFC.SetTheory.InnerModel.Momega_witness_record_d Kp A u a i s w v' → v' = v) ∧
      YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c X u a i s x ∧
      ∀ c' Q' n' P' r', YesMetaZFC.SetTheory.Internal.Spred_d I c' X A Q' →
        YesMetaZFC.SetTheory.Internal.Ss1_formula_d I ω a n' P' r' →
        YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c' X u a i s x := by
  intro M Z
  dsimp only
  intro ω E P B α β μ X Y j κ k K R L S₀ F zero one A C base
    U D e S u a i s x c Q n P₀ r lim ob ab source target sourceCode acceptable height
    μY large emb crit derived family active ne zeroX oneX oL cX baseC testSmall uX tu
    cut localShape aX uu iw xu localTrue tests hs ha
  obtain ⟨w, wX, record, query⟩ :=
    @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_small_tests_record_l M Z
      ω E P B α β μ X Y j κ k K R L S₀ F zero one A C base U D e S u a i s x c Q n P₀ r
      lim ob ab source target sourceCode acceptable height μY large emb crit derived family
      active ne zeroX oneX oL cX baseC testSmall uX tu cut localShape aX uu iw xu localTrue tests hs ha
  obtain ⟨v, tuple, head⟩ := YesMetaZFC.SetTheory.InnerModel.momega_record_value_iff_l.mp record
  refine ⟨w, wX, ⟨v, tuple, head, ?_, ?_⟩, query, ?_⟩
  · obtain ⟨T, p, tag, inside, _, _, _⟩ := tuple
    intro q
    have tX := (tag.mem_l M sourceCode.transitive wX).1
    exact sourceCode.transitive T tX (v q) (inside q)
  · intro v' other
    exact YesMetaZFC.SetTheory.InnerModel.Momega_witness_record_d.fields_unique_l other tuple
  · intro c' Q' n' P' r' code' formula'
    have reread := YesMetaZFC.SetTheory.InnerModel.momega_witness_record_value_l
      Z sourceCode.omega source code' formula' iw wX tuple
    exact head ▸ reread.2
