import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredSuccessorReadback
import YesMetaZFC.Model.SetTheory.LevyReflection
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.RelativeSharpCodeImage
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.MeasuredNamedCodeImage
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredNamedCode
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredClassTruth
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredNamedReflection
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredInitialInclusion
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredInitialTuple
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredCofinalTruth
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredCommonReflection

theorem Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ U zero X R H A₀ n m : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := fun a : M.Domain => YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
  let nameQuery {r : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula r)
      (closed : p.FreeClosed) : YesMetaZFC.SetTheory.Lr_formula :=
    ⟨r + 1, YesMetaZFC.SetTheory.InnerModel.sharp_named_formula_m p .newest (fun i => .bound i.succ),
      YesMetaZFC.SetTheory.InnerModel.sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl)⟩
  let readBit (a D bit Y T W : M.Domain) (nameY : M.mem a Y) (nameW : M.mem a W)
      (tr : M.TransitiveSet W) (inside : M.mem Y W)
      {r : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula r) : Prop :=
    let S := YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ⟨⟨a, nameY⟩⟩
    let V := YesMetaZFC.SetTheory.InnerModel.rt_model_l W ⟨⟨a, nameW⟩⟩
    ∀ g : Fin r → S.Domain, (∀ i, M.mem (g i).val T) →
      (∀ i j, i < j → M.mem (g i).val (g j).val) →
      (M.mem bit D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
        (fun x : V.Domain => M.mem x.val a)
        (⟨fun i => ⟨(g i).val, tr Y inside (g i).val (g i).property⟩,
          fun _ => ⟨a, nameW⟩⟩ : YesMetaZFC.SetTheory.Env V r) p)
  YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H A₀ →
  M.IsOmega ω → M.IsCardinal I κ → M.mem ω κ →
  ∀ (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U),
    (∀ x, ¬ M.mem x zero) → M.mem n ω → M.mem m ω → M.mem zero n → M.mem n m →
    ∃ F G,
      YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ n F ∧
      YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ m G ∧
      M.IsRestrictionOf I F G n ∧
      ∀ {s t : M.Domain}, M.SuccessorOf t s → M.mem t n →
        ∃ a D, M.PairMember I s a F ∧ M.PairMember I t D F ∧
          M.PairMember I s a G ∧ M.PairMember I t D G ∧
          ∃ (A B : YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_source_m Z ω κ U a)
            (f g : M.Domain → M.Domain)
            (nameLeft : M.mem a (f A.X)) (nameRight : M.mem a (g B.X)),
            A.D = D ∧ B.D = D ∧ A.X = B.X ∧ f = g ∧ f a = a ∧ f D = D ∧
            M.mem κ (f κ) ∧ (∀ x, M.mem x κ → f x = x) ∧
            (∀ x : M.Domain, ∃ q,
              YesMetaZFC.SetTheory.LargeCardinal.Nu_image_d I measure.ultra.1 x q ∧
              YesMetaZFC.SetTheory.LargeCardinal.Nu_collapse_value_d Z measure.ultra q (f x)) ∧
            YesMetaZFC.SetTheory.InnerModel.Ja_value_d a (f A.α) (f A.X) ∧
            YesMetaZFC.SetTheory.InnerModel.Ja_value_d a (g B.α) (g B.X) ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ (f A.E) ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ (g B.E) ∧
            ∀ queries : List YesMetaZFC.SetTheory.Lr_formula,
              ∃ (β W : (L a).Domain) (name : M.mem a W.val) (tr : M.TransitiveSet W.val)
                (shortInside : M.mem (f A.X) W.val) (longInside : M.mem (g B.X) W.val),
                YesMetaZFC.SetTheory.V_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
                  (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.ja_model_zf_l Z a))) β W ∧
                (L a).IsLimitOrdinal β ∧
                (∀ q ∈ queries, YesMetaZFC.SetTheory.Lr_reflect_d (M := L a) q.2.val W) ∧
                ∀ {r : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula r) (closed : p.FreeClosed),
                  nameQuery p closed ∈ queries →
                  ∃ len q l P u num bit : M.Domain,
                    YesMetaZFC.SetTheory.Internal.Num_d r len ∧
                    YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l P u ∧
                    YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧
                    YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω ∧
                    readBit a D bit (f A.X) (f A.H) W.val nameLeft name tr shortInside p ∧
                    readBit a D bit (g B.X) (g B.H) W.val nameRight name tr longInside p ∧
                    ∃ S h : M.Domain, M.IsSetBijectionFromTo I h len S ∧
                      M.IsIncreasingOrdinalSequence I h len ∧ M.MemberSubset S A.H ∧ M.MemberSubset S B.H ∧
                      ∃ x : Fin r → M.Domain, ∀ i, ∃ k,
                        YesMetaZFC.SetTheory.Internal.Num_d i.val k ∧
                        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k (x i) h ∧
                        M.mem (x i) (f A.H) ∧ M.mem (x i) (g B.H) := by
  intro M C ω κ U zero X R H A₀ n m Z I L nameQuery readBit
  intro code hw card above measure empty nω mω zeroIn proper
  obtain ⟨F, G, short, long, cut, edges⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d.measured_reflected_named_prefix_l
      C code hw card above measure empty nω mω zeroIn proper
  refine ⟨F, G, short, long, cut, ?_⟩
  intro s t next inside
  obtain ⟨a, D, prevF, rowF, prevG, rowG, edge, _, reflect⟩ := edges next inside
  let A := edge.agreement.short_source
  let B := edge.agreement.long_source
  let left := edge.short_window
  let right := edge.long_window
  have sameImage : left.image = right.image := funext fun x =>
    YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d.unique_l
      (left.diagonal x) (right.diagonal x)
  have codeEq : A.D = D := edge.agreement.codes.1
  have fixedCode : left.image D = D :=
    (congrArg left.image codeEq).symm.trans (left.fixed_code.trans codeEq)
  refine ⟨a, D, prevF, rowF, prevG, rowG, A, B, left.image, right.image, left.name_mem,
    right.name_mem, codeEq, edge.agreement.codes.2, edge.agreement.layer.2.1, sameImage,
    left.fixed_name, fixedCode, left.critical_move, left.fixed_below, left.diagonal,
    left.layer, right.layer, edge.critical_rows.1, edge.critical_rows.2, ?_⟩
  intro queries
  obtain ⟨both⟩ := reflect queries
  let W := both.reflection
  refine ⟨W.index, W.carrier, W.name_mem, W.transitive_l, both.short_inside, both.long_inside,
    W.rank, W.limit, W.reflect, ?_⟩
  intro r p closed listed
  have query : YesMetaZFC.SetTheory.InnerModel.sharp_named_reflection_query_l p closed ∈ queries := listed
  obtain ⟨len, q, l, P, u, num, bit, arity, form, number, pair, nat, _, readLeft, readRight⟩ :=
    both.read_cofinal_bit_l C above p closed query
  obtain ⟨len₀, _, _, _, _, _, _, S, h, arity₀, _, _, _, _,
    tuple, increasing, inA, inB, leftArgs, rightArgs, aligned, _, _⟩ :=
    both.read_common_initial_tuple_l C above p closed query
  have sameLen : len₀ = len := YesMetaZFC.SetTheory.Internal.num_unique_l Z.1 arity₀ arity
  refine ⟨len, q, l, P, u, num, bit, arity, form, number, pair, nat, ?_, ?_,
    S, h, sameLen ▸ tuple, sameLen ▸ increasing, inA, inB, fun i => (leftArgs i).val, ?_⟩
  · exact readLeft
  · exact readRight
  · intro i
    obtain ⟨_, k, index, row⟩ := aligned i
    have inS := tuple.1.1.output_mem_of_pairMember row
    have hiA := inA _ inS
    have hiB := inB _ inS
    have lowA := A.measure.ultra.1.1 A.H A.large _ hiA
    have lowB := B.measure.ultra.1.1 B.H B.large _ hiB
    have movedA := (left.member_image_l (leftArgs i).val A.H).mp hiA
    have movedB := (right.member_image_l (leftArgs i).val B.H).mp hiB
    have targetA : M.mem (leftArgs i).val (left.image A.H) :=
      Eq.mp (congrArg (fun x : M.Domain => M.mem x (left.image A.H))
        (left.fixed_below (leftArgs i).val lowA)) movedA
    have targetB : M.mem (leftArgs i).val (right.image B.H) :=
      Eq.mp (congrArg (fun x : M.Domain => M.mem x (right.image B.H))
        (right.fixed_below (leftArgs i).val lowB)) movedB
    exact ⟨k, index, row, targetA, targetB⟩
