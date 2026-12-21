import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativePrefix
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength

/-! # Devlin V.4.2 的实际导集图与逐行基数下界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sharp_derivative_cut_d / sharp_derivative_cut_m (κ F i A) in M using I :=
  ⟪∃ V, Formula.satisfies_orderedPairMem_iff(i,V,F) ∧
    ∀ x, x ∈ A ↔ x ∈ V ∧ x ∈ κ⟫

private theoremₛ derivative_cut_step_l {κ A V x : M.Domain}
    (ord : M.IsOrdinal κ) (xκ : M.mem x κ)
    (cut : ∀ y, M.mem y A ↔ M.mem y V ∧ M.mem y κ) :
    Sharp_tail_successor_d I A x ↔ Sharp_tail_successor_d I V x := by
  have same (y : M.Domain) : M.mem y A ∧ M.mem y x ↔ M.mem y V ∧ M.mem y x :=
    ⟨fun h => ⟨((cut y).mp h.1).1, h.2⟩,
      fun h => ⟨(cut y).mpr ⟨h.1, ord.transitive x xκ y h.2⟩, h.2⟩⟩
  constructor
  · rintro ⟨xA, B, spec, large⟩
    exact ⟨((cut x).mp xA).1, B, fun y => (spec y).trans (same y), large⟩
  · rintro ⟨xV, B, spec, large⟩
    exact ⟨(cut x).mpr ⟨xV, xκ⟩, B, fun y => (spec y).trans (same y).symm, large⟩

namespace SharpTailHistory_d

/-- 对整张原图逐行截取序数前缀，内部替代给出截后递归图。 -/
theoremₛ derivative_restrict_l (Z : M.Models ZF)
    {τ U F θ κ : M.Domain} (history : SharpTailHistory_d I τ U F)
    (length : M.IsOrdinal θ) (short : M.MemberSubset θ τ) (ord : M.IsOrdinal κ) :
    ∃ T G, (∀ x, M.mem x T ↔ M.mem x U ∧ M.mem x κ) ∧ SharpTailHistory_d I θ T G ∧
      ∀ i A, M.PairMember I i A G ↔ M.mem i θ ∧ ∃ V, M.PairMember I i V F ∧
        ∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x κ := by
  obtainₛ T, tcut := ⟪x ∈ U | x ∈ κ⟫
  obtainₛ R, range, G, graph, read := ⟪i ∈ θ ↦ A | Sharp_derivative_cut_d(κ, F, i, A)⟫ using I
  case total =>
    intro i hi
    obtain ⟨V, iV⟩ := (history.sequence.2.2 i).mp (short i hi)
    obtainₛ A, cut := ⟪x ∈ V | x ∈ κ⟫
    exact ⟨A, V, iV, cut⟩
  case unique =>
    intro i _ A B hA hB
    obtain ⟨V, iV, aCut⟩ := hA
    obtain ⟨W, iW, bCut⟩ := hB
    have same := history.sequence.2.1.2 i V W iV iW
    subst W
    exact Z.1.eq_of_same_members A B (fun x => (aCut x).trans (bCut x).symm)
  refine ⟨T, G, tcut, ⟨⟨length, graph.1, graph.2.1⟩, ?_⟩, read⟩
  intro i A iA x
  obtain ⟨hi, V, iV, aCut⟩ := (read i A).mp iA
  constructor
  · intro hx
    obtain ⟨xV, xκ⟩ := (aCut x).mp hx
    obtain ⟨xU, earlier⟩ := (history.read i V iV x).mp xV
    refine ⟨(tcut x).mpr ⟨xU, xκ⟩, ?_⟩
    intro j B ji jB
    obtain ⟨_, W, jW, bCut⟩ := (read j B).mp jB
    exact (derivative_cut_step_l I ord xκ bCut).mpr (earlier j W ji jW)
  · rintro ⟨xT, earlier⟩
    obtain ⟨xU, xκ⟩ := (tcut x).mp xT
    refine (aCut x).mpr ⟨(history.read i V iV x).mpr ⟨xU, ?_⟩, xκ⟩
    intro j W ji jW
    have jθ := length.transitive i hi j ji
    obtain ⟨B, jB⟩ := (graph.2.1 j).mp jθ
    obtain ⟨_, W', jW', bCut⟩ := (read j B).mp jB
    have same := history.sequence.2.1.2 j W' W jW' jW
    subst W'
    exact (derivative_cut_step_l I ord xκ bCut).mp (earlier j B ji jB)

/-- 顶级包含 κ 时，每个较早截后行与 κ 等势，且其成员序型为 κ。 -/
theoremₛ derivative_capacity_l (Z : M.Models ZF)
    {τ U F θ W χ κ γ b : M.Domain} (history : SharpTailHistory_d I τ U F)
    (ord : M.IsOrdinal χ)
    (base : ∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (top : M.PairMember I θ W F) (point : M.mem κ W) :
    ∃ T G, (∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      SharpTailHistory_d I θ T G ∧ M.IsCardinal I κ ∧
      (∀ i A, M.PairMember I i A G ↔ M.mem i θ ∧ ∃ V, M.PairMember I i V F ∧
        ∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x κ) ∧
      ∀ i A, M.PairMember I i A G →
        ∃ r H, Or_subset_rank_d I A κ r ∧ M.IsSetBijectionFromTo I H κ A ∧ M.IsCofinalSubset A κ := by
  have κU := ((history.read θ W top κ).mp point).1
  have κχ := ((base κ).mp κU).1
  have card := ((base κ).mp κU).2.2.1.1
  have θτ := (history.sequence.2.2 θ).mpr ⟨W, top⟩
  obtain ⟨T, G, tcut, closed, read⟩ := derivative_restrict_l I Z history
    (history.sequence.1.mem θτ) (history.sequence.1.transitive θ θτ) card.1
  refine ⟨T, G, ?_, closed, card, read, ?_⟩
  · intro x
    refine (tcut x).trans ⟨fun h => ⟨h.2, ((base x).mp h.1).2⟩, ?_⟩
    rintro ⟨xκ, bx, typed⟩
    exact ⟨(base x).mpr ⟨ord.transitive κ κχ x xκ, bx, typed⟩, xκ⟩
  · intro i A iA
    obtain ⟨hi, V, iV, cut⟩ := (read i A).mp iA
    obtain ⟨B, r, spec, cofinal, rank⟩ := derivative_prefix_order_l I Z history base hi iV top κ point
    have same := Z.1.eq_of_same_members B A (fun x => (spec x).trans (cut x).symm)
    subst B
    obtain ⟨H, bij⟩ := ZF.exists_inverseBijection Z I rank.2.1
    exact ⟨r, H, rank, bij, cofinal⟩

end SharpTailHistory_d

/-- 包含 θ 行及 κ 点的原历史可在两个序数后继上实际构造。 -/
theoremₛ sharp_gamma_derivative_frame_l (Z : M.Models ZF) {θ κ γ b : M.Domain}
    (oθ : M.IsOrdinal θ) (oκ : M.IsOrdinal κ) :
    ∃ τ χ U F W, M.SuccessorOf τ θ ∧ M.SuccessorOf χ κ ∧ M.IsOrdinal χ ∧
      (∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      SharpTailHistory_d I τ U F ∧ M.PairMember I θ W F := by
  let k := ZF.modelsKP Z
  obtain ⟨τ, sθ⟩ := KP.exists_successor k θ
  obtain ⟨χ, sκ⟩ := KP.exists_successor k κ
  obtain ⟨U, F, base, history⟩ := sharp_gamma_tail_history_l I Z
    (KP.successor_isOrdinal k oθ sθ) χ γ b
  obtain ⟨W, top⟩ := (history.sequence.2.2 θ).mp sθ.predecessor_mem
  exact ⟨τ, χ, U, F, W, sθ, sκ, KP.successor_isOrdinal k oκ sκ, base, history, top⟩

/-- 每个 γ 型零基数都在 γ 上方，故以 γ 为截点时零行保留原文的全部点。 -/
theoremₛ sharp_gamma_zero_above_l (Z : M.Models ZF) {γ x : M.Domain}
    (typed : Sharp_gamma_zero_d I γ x) : M.mem γ x := by
  obtain ⟨μ, high, cf⟩ := typed.2
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  exact (cf.minimal (seq.isLimitOrdinal.hasCofinalOrdinalSequence_self Z I)).elim
    (fun e => e ▸ high) (fun lt => seq.isLimitOrdinal.1.transitive μ lt γ high)

end YesMetaZFC.SetTheory.InnerModel
