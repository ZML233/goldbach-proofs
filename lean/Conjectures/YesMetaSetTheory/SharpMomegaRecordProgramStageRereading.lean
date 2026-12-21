import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn.ActiveHullRecordTable
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.PrefixOrdinalInjection
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordEnumeration
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordSelection
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordRead
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullReplay
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullEnumeration
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordProjectum
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunNumbers
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunFormulaCode
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordCall
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordCallRead
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunRows
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunMatrix
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunFormula
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunRead
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunSyntax

theorem Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let ordPair := YesMetaZFC.SetTheory.Oc_pair_d I
  let seqCode := YesMetaZFC.SetTheory.Oc_seq_d I
  let formulaCode := YesMetaZFC.SetTheory.Internal.Ss1_formula_d I
  let jensenLevel := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let hullOf := YesMetaZFC.SetTheory.Fc_hull_d I
  let passiveOrder := YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d (M := M)
  let predicateCut := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let leastReturn := YesMetaZFC.SetTheory.InnerModel.Ra_s1_select_d I
  let sequenceSpace := YesMetaZFC.SetTheory.Fseq_space_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let recordValue := YesMetaZFC.SetTheory.InnerModel.Momega_record_value_d Kp
  let recordSelect := YesMetaZFC.SetTheory.InnerModel.Momega_record_select_d Kp
  let activePredicate := YesMetaZFC.SetTheory.InnerModel.Momega_active_predicate_d (M := M)
  let predicateCode := YesMetaZFC.SetTheory.Internal.Spred_d I
  let row := fun (ω X G n V R j y q : M.Domain) =>
    ∃ tag d, ordPair tag d q ∧
      ((YesMetaZFC.SetTheory.Internal.Num_d 0 tag ∧ M.mem d ω ∧ y = d) ∨
        (YesMetaZFC.SetTheory.Internal.Num_d 1 tag ∧
          ∃ z e i c a w b s t p,
            ordPair z e d ∧
            ordPair i c e ∧
            YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a z ∧
            seqCode ω w c ∧
            M.IsSetFunctionFromTo I w b n ∧
            (∀ l h, entry l h w →
              ∃ x, entry l x s ∧
                entry h x V ∧
                YesMetaZFC.SetTheory.InnerModel.Ra_sp_lower_d R h j) ∧
            M.IsSetFunctionFromTo I s b X ∧
            pair t a i ∧ pair p t s ∧
            entry p y G))
  let program := fun (ω X G z x p r d n P R j V : M.Domain) =>
      ordPair p d z ∧ ordPair r j d ∧
      seqCode ω P p ∧ seqCode ω R r ∧
      M.mem n ω ∧ M.IsSetFunctionFromTo I P n ω ∧ M.IsSetFunctionFromTo I R n ω ∧
      M.IsSetFunctionFromTo I V n X ∧ entry j x V ∧
      ∀ l y q, entry l y V → entry l q P → row ω X G n V R l y q
  let code := fun (ω X G z x : M.Domain) =>
    M.mem z ω ∧ ∃ p r d n P R j V, program ω X G z x p r d n P R j V
  let selectByValue := fun (X A u W T S p x w : M.Domain) =>
    M.mem x X ∧ M.mem w X ∧
      ∃ t, M.mem t T ∧ ∃ s, M.mem s S ∧ ∃ a i,
        pair p t s ∧ pair t a i ∧
        recordValue A u a i s w x ∧
        (∀ y, M.mem y X → entry y x W →
          ¬ ∃ v, M.mem v X ∧ recordValue A u a i s v y) ∧
        ∀ v, M.mem v X → entry v w W →
          ¬ recordValue A u a i s v x
  (∀ {ω E α β X F zero one A c R W C T S G H B D j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : jensenLevel E α X)
    (ob : M.IsOrdinal β) (whole : passiveOrder E β X W)
    (active : activePredicate X E F zero one A) (ne : zero ≠ one)
    (hs : predicateCode c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, predicateCut A U D → M.mem D X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, formulaCode ω a n P r)
    (labels : M.IsCartesianProduct I T C ω) (params : sequenceSpace ω X S)
    (table : ∀ p x, entry p x G ↔
      leastReturn ω c X zero W T S p x)
    (hull : hullOf ω X T G ω H)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d H) (tb : M.TransitiveSet B)
    (emb : YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I B D X A j)
    (bij : M.IsSetBijectionFromTo I j B H) (zeroω : M.mem zero ω),
    ∃ dom Gr N f g, M.IsSetFunctionFromTo I Gr dom X ∧
      (∀ p x, entry p x Gr ↔
        recordSelect X A zero W T S p x) ∧
      hullOf ω X T Gr ω H ∧
      M.MemberSubset N ω ∧ M.IsSetFunctionFromTo I f N H ∧
      M.IsSetSurjectiveOnto I f N H ∧ M.IsRangeOf I H f ∧
      (∀ z, M.mem z N ↔ ∃ x, code ω X Gr z x) ∧
      (∀ z x, entry z x f ↔ code ω X Gr z x) ∧
      M.IsSetFunctionFromTo I g ω H ∧ M.IsSetSurjectiveOnto I g ω H ∧ M.IsRangeOf I H g ∧
      (∀ z x, entry z x g ↔
        M.mem z ω ∧ (entry z x f ∨ (¬ M.mem z N ∧ x = zero))) ∧
      (∀ (ρ : YesMetaZFC.SetTheory.Env
        (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) hs.1.2.1) 4)
        (zeroX : M.mem zero X),
        (ρ.bound 0).val = zero →
          ∃ φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 6,
            YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d φ ∧ φ.FreeClosed ∧
              ∀ p t, M.mem t T → M.mem (ρ.bound 3).val S →
                pair p t (ρ.bound 3).val →
                pair t (ρ.bound 1).val (ρ.bound 2).val →
                ∀ x : {y // M.mem y X},
                  YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ((ρ.push ⟨zero, zeroX⟩).push x) φ ↔
                    entry p x.val Gr) ∧
      ∀ z x, entry z x f →
        ∃ p r d n P R j V, program ω X Gr z x p r d n P R j V ∧
          ∀ l y, entry l y V → M.mem y H ∧
            ∃ d' z', M.mem z' ω ∧ ordPair r l d' ∧
              ordPair p d' z' ∧ entry z' y f) ∧
  (∀ {ω E α X A c R u W C T S dom G H : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : jensenLevel E α X)
    (hs : predicateCode c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, predicateCut A U D → M.mem D X)
    (uX : M.mem u X) (order : M.IsSetCodedWellOrder I W X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, formulaCode ω a n P r)
    (labels : M.IsCartesianProduct I T C ω) (graph : M.IsSetFunctionFromTo I G dom X)
    (table : ∀ p x, entry p x G ↔
      leastReturn ω c X u W T S p x)
    (hull : hullOf ω X T G ω H),
    ∃ Gr N f, M.IsSetFunctionFromTo I Gr dom X ∧
      (∀ p w, entry p w Gr ↔ ∃ x, selectByValue X A u W T S p x w) ∧
      M.MemberSubset N ω ∧ M.IsSetFunctionFromTo I f N H ∧ M.IsSetSurjectiveOnto I f N H ∧ M.IsRangeOf I H f ∧
      (∀ z, M.mem z N ↔ ∃ x, code ω X G z x) ∧
      (∀ z x, entry z x f ↔ code ω X G z x) ∧
      ∀ n V R l y q, row ω X G n V R l y q →
        (∃ tag, YesMetaZFC.SetTheory.Internal.Num_d 0 tag ∧ ordPair tag y q ∧ M.mem y ω) ∨
        ∃ tag d p w, YesMetaZFC.SetTheory.Internal.Num_d 1 tag ∧ ordPair tag d q ∧
          entry p w Gr ∧ selectByValue X A u W T S p y w ∧
          ∀ t s a i, M.mem t T → M.mem s S → pair p t s →
            pair t a i →
            (recordSelect X A u W T S p y ↔
              ∀ v, M.mem v X → entry v w W →
                ∀ x, M.mem x X → recordValue A u a i s v x → x = y)) ∧
  (∀ {ω E α β X F zero one A c R W C T S G H B D j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : jensenLevel E α X)
    (ob : M.IsOrdinal β) (whole : passiveOrder E β X W)
    (active : activePredicate X E F zero one A) (ne : zero ≠ one)
    (hs : predicateCode c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ L, predicateCut A U L → M.mem L X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, formulaCode ω a n P r)
    (labels : M.IsCartesianProduct I T C ω) (params : sequenceSpace ω X S)
    (table : ∀ p x, entry p x G ↔
      leastReturn ω c X zero W T S p x)
    (hull : hullOf ω X T G ω H)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d H) (tb : M.TransitiveSet B)
    (emb : YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I B D X A j)
    (bij : M.IsSetBijectionFromTo I j B H)
    (fixed : ∀ n, M.mem n ω → M.PairMember I n n j) (zeroω : M.mem zero ω),
    ∃ c' R' Q, predicateCode c' B D R' ∧ ¬ M.mem Q B ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_s1_subset_d I ω c' B ω Q ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω c' B ω) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ω E α β X F zero one A c R W C T S G H B D j hw oa source ob whole active ne
      hs amen codes labels params table hull rud tb emb bij zeroω
    let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
    obtain ⟨dom, Gr, N, f, g, graph, read, recordHull, sub, fFn, onto, fRange,
      domain, lookup, total, totalOnto, totalRange, totalLookup, operation⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_record_hull_enumeration_l Z hw oa source
        ob whole active ne hs amen codes labels params table hull rud tb emb bij zeroω
    refine ⟨dom, Gr, N, f, g, graph, read, recordHull, sub, fFn, onto, fRange,
      domain, lookup, total, totalOnto, totalRange, totalLookup, operation, ?_⟩
    intro z x zx
    obtain ⟨_, p, r, d, n, P, rankTable, j₀, V, hz, hd, hp, hr, nw, fp, fr, fv, jx, rows⟩ :=
      (lookup z x).mp zx
    refine ⟨p, r, d, n, P, rankTable, j₀, V, ⟨hz, hd, hp, hr, nw, fp, fr, fv, jx, rows⟩, ?_⟩
    intro l y ly
    have lw := (hw.isOrdinal Kp).transitive n nw l (fv.input_mem_of_pairMember ly)
    have pw := YesMetaZFC.SetTheory.oc_seq_natural_l I Z hw fp hp
    have rw := YesMetaZFC.SetTheory.oc_seq_natural_l I Z hw fr hr
    obtain ⟨d', dw, hd'⟩ :=
      YesMetaZFC.SetTheory.InnerModel.momega_nat_pair_code_l Z hw rw lw
    obtain ⟨z', zw, hz'⟩ :=
      YesMetaZFC.SetTheory.InnerModel.momega_nat_pair_code_l Z hw pw dw
    have readStage : YesMetaZFC.SetTheory.InnerModel.Momega_hull_code_d Kp ω X Gr z' y :=
      ⟨zw, p, r, d', n, P, rankTable, l, V, hz', hd', hp, hr, nw, fp, fr, fv, ly, rows⟩
    have edge := (lookup z' y).mpr readStage
    exact ⟨fFn.output_mem_of_pairMember edge, d', z', zw, hd', hz', edge⟩
  · exact @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_record_by_value_hull_enumeration_l M Z
  · exact @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_active_hull_first_projectum_l M Z
