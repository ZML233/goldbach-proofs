import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassSemantics
import YesMetaZFC.Model.SetTheory.Internal.SyntaxSource
import Conjectures.YesMetaSetTheory.SharpNondomesticWoodinCutReadback.TopExtenderWoodinTransfer
import Conjectures.YesMetaSetTheory.SharpNondomesticWoodinCutReadback.TopExtenderWoodinRankSyntax

theorem Conjectures.YesMetaSetTheory.SharpNondomesticWoodinCutReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω c₀ : M.Domain} (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d Z ω c₀)
  (root : let s := h.stage h.root
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    YesMetaZFC.SetTheory.LargeCardinal.Nd_cardinals_cofinal_d
      (N := YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := s.relation) s.model.1.2.1)
      YesMetaZFC.SetTheory.LargeCardinal.nd_woodin_m ⟨s.critical, s.source.cardinal_mem⟩)
  (a : (h.class_model_l Z).Domain) (oa : (h.class_model_l Z).IsOrdinal a),
  ∃ (i : {j : M.Domain // M.IsOrdinal j}) (δ : M.Domain)
    (hδ : M.mem δ (h.cut Z i)) (hω : M.mem ω (h.cut Z i)),
    (h.class_model_l Z).mem a (h.include_cut_l Z i ⟨δ, hδ⟩) ∧
    (∃ hd : M.mem δ (h.stage i).carrier,
      let s := h.stage i
      let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
      let N := YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := s.relation) s.model.1.2.1
      let κ : N.Domain := ⟨s.critical, s.source.cardinal_mem⟩
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
        (⟨Fin.cases ⟨δ, hd⟩ (fun _ => κ), fun _ => κ⟩ : YesMetaZFC.SetTheory.Env N 2)
        YesMetaZFC.SetTheory.LargeCardinal.nd_woodin_m) ∧
    (let s := h.stage i
     let P := h.cut_model_l Z i
     let X := YesMetaZFC.SetTheory.InnerModel.rt_model_l s.carrier ⟨⟨ω, s.source.omega_mem⟩⟩
     let J := YesMetaZFC.SetTheory.Internal.rt_pair_l s.source.transitive
       ⟨⟨ω, s.source.omega_mem⟩⟩ Z.1 (s.source.algebra_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)).pair
     let lift : P.Domain → X.Domain := fun z =>
       ⟨z.val, s.source.transitive (h.cut Z i) (h.cut_rank_l Z i).member z.val z.property⟩
     let w : P.Domain := ⟨ω, hω⟩
     ∀ (A : P.Domain) (E C : X.Domain),
       X.IsFunctionSpace J E (lift w) (lift A) →
       YesMetaZFC.SetTheory.Internal.Scode_d J (lift w) C →
       ∃ (hE : M.mem E.val (h.cut Z i)) (hC : M.mem C.val (h.cut Z i)),
         P.IsFunctionSpace (h.cut_pair_l Z i) ⟨E.val, hE⟩ w A ∧
         YesMetaZFC.SetTheory.Internal.Scode_d (h.cut_pair_l Z i) w ⟨C.val, hC⟩ ∧
         ∀ f : X.Domain, M.mem f.val E.val →
           ∃ hf : M.mem f.val (h.cut Z i),
             P.IsSetFunctionFromTo (h.cut_pair_l Z i) ⟨f.val, hf⟩ w A ∧
             (h.class_model_l Z).mem
               (h.include_cut_l Z i ⟨f.val, hf⟩) (h.include_cut_l Z i ⟨E.val, hE⟩)) := by
  intro M Z ω c₀ h root a oa
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  have aOrdinal := (h.class_ordinal_l Z a).mp oa
  have omegaOrdinal : M.IsOrdinal ω := (h.stage h.root).source.omega.isOrdinal K
  obtain ⟨i, ha, hw⟩ :
      ∃ i : {j : M.Domain // M.IsOrdinal j}, M.mem a.val (h.cut Z i) ∧ M.mem ω (h.cut Z i) := by
    rcases YesMetaZFC.SetTheory.KP.ordinal_trichotomy_l K aOrdinal omegaOrdinal with same | earlier | later
    · obtain ⟨i, hi⟩ := h.cut_covers_ordinals_l Z a.val aOrdinal
      have omegaMem : M.mem ω (h.cut Z i) :=
        Eq.mp (congrArg (fun b : M.Domain => M.mem b (h.cut Z i)) same) hi
      exact ⟨i, hi, omegaMem⟩
    · obtain ⟨i, hi⟩ := h.cut_covers_ordinals_l Z ω omegaOrdinal
      exact ⟨i, h.cut_transitive_l Z i ω hi a.val earlier, hi⟩
    · obtain ⟨i, hi⟩ := h.cut_covers_ordinals_l Z a.val aOrdinal
      exact ⟨i, hi, h.cut_transitive_l Z i a.val hi ω later⟩
  let s := h.stage i
  let cut := h.cut_rank_l Z i
  let N := YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := s.relation) s.model.1.2.1
  let κ : N.Domain := ⟨s.critical, s.source.cardinal_mem⟩
  let x : N.Domain := ⟨a.val, s.source.transitive (h.cut Z i) cut.member a.val ha⟩
  have below := cut.hierarchy.ordinal_height_l Z s.source.transitive cut.member aOrdinal ha
  obtain ⟨δ, δκ, xδ, word⟩ := h.stage_woodins_from_root_l Z i root x
    ((YesMetaZFC.SetTheory.Internal.smem_member_l I s.model.1 s.model.2 x κ).mpr below)
  have small := (YesMetaZFC.SetTheory.Internal.smem_member_l I s.model.1 s.model.2 δ κ).mp δκ
  have δcut := cut.hierarchy.ordinal_subset_l Z s.source.transitive cut.member δ.val small
  refine ⟨i, δ.val, δcut, hw,
    (YesMetaZFC.SetTheory.Internal.smem_member_l I s.model.1 s.model.2 x δ).mp xδ,
    ⟨δ.property, word⟩, ?_⟩
  dsimp only
  intro A E C space codes
  let nx : Nonempty {y : M.Domain // M.mem y s.carrier} := ⟨⟨ω, s.source.omega_mem⟩⟩
  let nv := h.cut_nonempty_l Z i
  have limit := h.stage_critical_limit_l Z i
  have px := (s.source.algebra_l K).pair
  have pv : ∀ b c, M.mem b (h.cut Z i) → M.mem c (h.cut Z i) →
      ∃ p, M.mem p (h.cut Z i) ∧ YesMetaZFC.SetTheory.Pair_d M p b c := by
    intro b c hb hc
    obtain ⟨p, hp, pair⟩ := px b c
      (s.source.transitive (h.cut Z i) cut.member b hb)
      (s.source.transitive (h.cut Z i) cut.member c hc)
    exact ⟨p, cut.hierarchy.pair_mem_l Z s.source.transitive cut.member limit hb hc hp pair, pair⟩
  obtain ⟨hE, cutAssignments⟩ := YesMetaZFC.SetTheory.LargeCardinal.nd_cut_assignment_space_l
    Z s.source.transitive cut limit nx nv px pv ω hw A E space
  obtain ⟨hC, cutCodes⟩ := YesMetaZFC.SetTheory.LargeCardinal.nd_cut_formula_codes_l
    Z s.source cut limit nx nv pv hw C codes
  refine ⟨hE, hC, cutAssignments, cutCodes, fun f hf => ?_⟩
  have fCut := h.cut_transitive_l Z i E.val hE f.val hf
  exact ⟨fCut, (cutAssignments ⟨f.val, fCut⟩).mp hf, hf⟩
