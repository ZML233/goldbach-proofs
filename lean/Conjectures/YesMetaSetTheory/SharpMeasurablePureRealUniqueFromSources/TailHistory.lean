import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailSet
import YesMetaZFC.SetTheory.Ord.Recursion

/-! # Devlin §4.2 的 γ 型尾集历史 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 每一级保留起始尾集中的点，并对全部此前尾集满足基数密度。 -/
private set_predicate Sharp_tail_stage_d / sharp_tail_stage_m (U H V) in M using I :=
  ⟪∀ x, x ∈ V ↔ x ∈ U ∧
    (∀ j W, Formula.satisfies_orderedPairMem_iff(j, W, H) → Sharp_tail_successor_d(W, x))⟫

structure SharpTailHistory_d (θ U F : M.Domain) : Prop where
  sequence : M.IsSequenceOfLength I F θ
  read : ∀ i V, M.PairMember I i V F → ∀ x,
    M.mem x V ↔ M.mem x U ∧ ∀ j W, M.mem j i → M.PairMember I j W F →
      Sharp_tail_successor_d I W x

/-- 用唯一值的内部递归收集整个序数长度上的尾集图。 -/
theoremₛ sharp_tail_history_exists_l (z : M.Models ZF) {θ U : M.Domain}
    (ord : M.IsOrdinal θ) : ∃ F, SharpTailHistory_d I θ U F := by
  let φ : BinarySchema 1 := {
    code := closedₛ sharp_tail_stage_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => U, fun _ => U⟩
  have sat H V : φ.denote ρ H V ↔ Sharp_tail_stage_d I U H V :=
    readₛ sharp_tail_stage_sat_l I z.1 ..
  have op : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro H _
    obtainₛ V, spec := ⟪x ∈ U |
      ∀ j W, Formula.satisfies_orderedPairMem_iff(j, W, H) → Sharp_tail_successor_d(W, x)⟫ using I
    refine ⟨V, (sat H V).mpr spec, fun W hW => ?_⟩
    exact z.1.eq_of_same_members W V (fun x => ((sat H W).mp hW x).trans (spec x).symm)
  obtain_dep ⟨F, history⟩ := ZF.recursiveSequence_exists z I ρ φ op ord
  refine ⟨F, history.1, fun i V iV x => ?_⟩
  have hi := (history.1.2.2 i).mpr ⟨V, iV⟩
  obtain_dep ⟨P, pre, step⟩ := history.2 i hi V iV
  exact ((sat P V).mp step x).trans (and_congr Iff.rfl
    ⟨fun h j W ji jW => h j W ((pre.2 j W).mpr ⟨ji, jW⟩),
      fun h j W jW => h j W ((pre.2 j W).mp jW).1 ((pre.2 j W).mp jW).2⟩)

namespace SharpTailHistory_d

variable {I}
variable {θ U F : M.Domain} (history : SharpTailHistory_d I θ U F)
include history

theoremₛ root_l {i V : M.Domain} (empty : ∀ j, ¬ M.mem j i)
    (iV : M.PairMember I i V F) (x : M.Domain) :
    M.mem x V ↔ M.mem x U :=
  (history.read i V iV x).trans
    ⟨And.left, fun hx => ⟨hx, fun j _ ji _ => (empty j ji).elim⟩⟩

theoremₛ edge_l {i j U₀ U₁ x : M.Domain}
    (ij : M.mem i j) (iU₀ : M.PairMember I i U₀ F) (jU₁ : M.PairMember I j U₁ F)
    (hx : M.mem x U₁) : Sharp_tail_successor_d I U₀ x :=
  ((history.read j U₁ jU₁ x).mp hx).2 i U₀ ij iU₀

/-- 跨阶段的嵌套和密度是递归图的推论。 -/
theoremₛ density_l {i j U₀ U₁ : M.Domain}
    (ij : M.mem i j) (iU₀ : M.PairMember I i U₀ F) (jU₁ : M.PairMember I j U₁ F) :
    M.MemberSubset U₁ U₀ ∧ ∀ x, M.mem x U₁ →
      ∃ A, M.MemberSubset A U₀ ∧ M.MemberSubset A x ∧ M.CardinalLessOrEqual I x A := by
  refine ⟨fun x hx => (history.edge_l ij iU₀ jU₁ hx).1, fun x hx => ?_⟩
  obtain_dep ⟨_, A, cut, size⟩ := history.edge_l ij iU₀ jU₁ hx
  exact ⟨A, fun y hy => ((cut y).mp hy).1, fun y hy => ((cut y).mp hy).2, size⟩

/-- 相邻级正是用原尾集与其各点的前段交集取出的后继型。 -/
theoremₛ successor_l (z : M.Models ZF) {i j U₀ U₁ : M.Domain}
    (step : M.SuccessorOf j i) (iU₀ : M.PairMember I i U₀ F) (jU₁ : M.PairMember I j U₁ F)
    (x : M.Domain) : M.mem x U₁ ↔ Sharp_tail_successor_d I U₀ x := by
  refine ⟨history.edge_l step.predecessor_mem iU₀ jU₁, fun h => ?_⟩
  refine (history.read j U₁ jU₁ x).mpr ⟨((history.read i U₀ iU₀ x).mp h.1).1, ?_⟩
  intro k W kj kW
  rcases (step k).mp kj with ki | eq
  · exact ((history.read i U₀ iU₀ x).mp h.1).2 k W ki kW
  · have e := z.1.eq_of_same_members k i eq
    subst k
    have same := history.sequence.2.1.2 i W U₀ kW iU₀
    exact same.symm ▸ h

/-- 非零极限处的尾集等于所有此前尾集的交。 -/
theoremₛ limit_l {j U₁ : M.Domain}
    (lim : M.IsLimitOrdinal j) (jU₁ : M.PairMember I j U₁ F) (x : M.Domain) :
    M.mem x U₁ ↔ ∀ i W, M.mem i j → M.PairMember I i W F → M.mem x W := by
  have hj := (history.sequence.2.2 j).mpr ⟨U₁, jU₁⟩
  have inTheta i (ij : M.mem i j) := history.sequence.1.transitive j hj i ij
  refine ⟨fun hx i W ij iW => (history.edge_l ij iW jU₁ hx).1, fun h => ?_⟩
  obtain_dep ⟨i, ij⟩ := lim.2.1
  obtain_dep ⟨W, iW⟩ := (history.sequence.2.2 i).mp (inTheta i ij)
  refine (history.read j U₁ jU₁ x).mpr ⟨((history.read i W iW x).mp (h i W ij iW)).1, ?_⟩
  intro k V kj kV
  obtain_dep ⟨l, lj, kl⟩ := lim.2.2 k kj
  obtain_dep ⟨R, lR⟩ := (history.sequence.2.2 l).mp (inTheta l lj)
  exact history.edge_l kl kV lR (h l R lj lR)

end SharpTailHistory_d

/-- 把截点以上的 γ 型 0 集合用作零级，构造见证全部后继和极限级的内部图。 -/
theoremₛ sharp_gamma_tail_history_l (z : M.Models ZF) {θ : M.Domain}
    (ord : M.IsOrdinal θ) (κ γ b : M.Domain) :
    ∃ U F, (∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      SharpTailHistory_d I θ U F := by
  obtain_dep ⟨U, spec, _⟩ := sharp_gamma_zero_tail_exists_l I z κ γ b
  obtain_dep ⟨F, history⟩ := sharp_tail_history_exists_l I z (U := U) ord
  exact ⟨U, F, spec, history⟩

end YesMetaZFC.SetTheory.InnerModel
