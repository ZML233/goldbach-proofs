import Conjectures.YesMetaSetTheory.SharpMeasurableSourceAtCardinal.PureFormulaMeasurableHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition

/-! # 同一 Jensen 层上的锐锋实数唯一性

Devlin 第 V 章 2.7–2.10。在极限指标处用初段的基数界控制不可辨识元
的高度。在不可数基数处，连续性与所有更早项的高度界迫使枚举固定该基数。
两份实数于是可用同一列正指标的 Aleph 数读回。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ sharp_ordinal_below_cardinal_l {a δ ν : M.Domain}
    (oa : M.IsOrdinal a) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) δ) (νδ : M.mem ν δ)
    (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a ν) : M.mem a δ := by
  have impossible := ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card νδ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa card.1 with eq | lt | gt
  · exact (impossible (eq ▸ bound)).elim
  · exact lt
  · obtain ⟨f, hf⟩ := bound
    obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (oa.transitive δ gt)
    exact (impossible (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hg hf)).elim

/-- 假定每个极限初段的序数高度受该初段的无限基数界控制。
    连续枚举在每个内部不可数基数指标处都取该基数本身。 -/
theoremₛ sharp_uncountable_coordinate_fixed_l {ω κ H f δ : M.Domain}
    (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f κ H)
    (normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) f κ)
    (size : ∀ β a ν, M.IsLimitOrdinal β → M.PairMember (kp_pair_l (ZF.modelsKP Z)) β a f →
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ν →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a ν)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω δ) (δκ : M.mem δ κ) :
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) δ δ f := by
  have oδ := card.1.1
  have oκ := normal.1.1.1.1
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have limδ := ZF.infiniteCardinal_isLimitOrdinal Z (kp_pair_l (ZF.modelsKP Z)) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw)
    ⟨card.1, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (oδ.transitive ω card.2)⟩
  have before {i a : M.Domain} (iδ : M.mem i δ) (ia : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i a f) :
      M.mem a δ := by
    obtain_dep ⟨ν, νδ, inf, iν, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z oδ card.2 iδ iδ
    obtain_dep ⟨β, sum, _⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) i ow
    have limβ := (ZF.ordinalAddition_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) (oδ.mem iδ)).limit_value
      (hw.isLimitOrdinal (ZF.modelsKP Z)) sum
    obtain_dep ⟨zero, empty, zeroω⟩ := hw.1.1
    have iβ : M.mem i β := (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow sum).mpr
      (Or.inr ⟨zero, zeroω, (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mpr rfl⟩)
    have βν := ZF.oa_omega_size_l Z (kp_pair_l (ZF.modelsKP Z)) hw inf iν sum
    have βδ := sharp_ordinal_below_cardinal_l Z limβ.1 card.1 νδ
      βν
    have βκ := oκ.transitive δ δκ β βδ
    obtain_dep ⟨b, _, fb⟩ := fn.2.2 β βκ
    have bδ := sharp_ordinal_below_cardinal_l Z (normal.1.1.2 β βκ b fb)
      card.1 νδ (size β b ν limβ fb inf βν)
    exact oδ.transitive b bδ a
      (normal.1.2 i (fn.input_mem_of_pairMember ia) β βκ iβ a b ia fb)
  obtain_dep ⟨a, _, da⟩ := fn.2.2 δ δκ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (normal.1.1.2 δ δκ a da) oδ with eq | lt | gt
  · exact Eq.mp (congrArg (fun x => M.PairMember (kp_pair_l (ZF.modelsKP Z)) δ x f) eq) da
  · have noDrop := nm_no_drop_l (kp_pair_l (ZF.modelsKP Z)) Z oκ fn (fun i j x y ij ix jy =>
      normal.1.2 i (fn.input_mem_of_pairMember ix) j (fn.input_mem_of_pairMember jy) ij x y ix jy)
    exact (noDrop δ a da lt).elim
  · obtain_dep ⟨r, S, cut, range, union⟩ := normal.2.2 δ δκ a ⟨limδ, da⟩
    obtain_dep ⟨y, yS, δy⟩ := (union δ).mp gt
    obtain ⟨i, iy⟩ := (range y).mp yS
    obtain ⟨iδ, iy'⟩ := (cut.2 i y).mp iy
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (oδ.transitive y (before iδ iy') δ δy)).elim

/-- 在背景模型中构造真实的图 \(i\mapsto\aleph_{i+1}\)，其值均为
    低于给定层界的不可数基数。 -/
private theoremₛ sharp_cardinal_omega_sequence_l {ω ell κ : M.Domain}
    (hw : M.IsOmega ω) (alephω : M.IsAlephNumber (kp_pair_l (ZF.modelsKP Z)) ω ω ell)
    (below : M.MemberSubset ell κ) :
    ∃ e, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω κ ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e ω ∧
      ∀ i a, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i a e → M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have wc := ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  have grows := ZF.aleph_isIncreasingOnOrdinals Z (kp_pair_l (ZF.modelsKP Z)) wc
  obtainₛ e, fn, read := ⟪i ∈ ω ↦ a ∈ κ | ∃ j ∈ ω, Formula.satisfies_isSuccessor_iff(j, i) ∧
    Formula.satisfies_isAlephNumber_iff(ω, j, a)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨j, step, hj⟩ := hw.1.2 i hi
    obtain_dep ⟨a, aleph, _⟩ := ZF.aleph_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω (ow.mem hj)
    exact ⟨a, j, hj, step, aleph⟩
  case unique =>
    intro i _ a b ha hb
    obtain_dep ⟨j, hj, nextJ, ja⟩ := ha
    obtain_dep ⟨l, _, nextL, lb⟩ := hb
    have same := Structure.SuccessorOf.eq Z.1 nextJ nextL
    subst l
    obtain_dep ⟨_, _, unique⟩ := ZF.aleph_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω (ow.mem hj)
    exact (unique a ja).trans (unique b lb).symm
  case bound =>
    intro i a _ ha
    obtain_dep ⟨j, hj, _, ja⟩ := ha
    exact below a (grows j ω (ow.mem hj) ow hj a ell ja alephω)
  have uncountable {i a : M.Domain} (ia : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i a e) :
      M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω a := by
    obtain_dep ⟨_, j, hj, step, ja⟩ := (read i a).mp ia
    obtain_dep ⟨zero, empty, _⟩ := hw.1.1
    have zj := (ow.mem hj).empty_mem_of_nonempty (ZF.modelsKP Z) ⟨i, step.predecessor_mem⟩ empty
    have oz := Structure.IsOrdinal.of_no_members empty
    have zeroValue : M.IsAlephNumber (kp_pair_l (ZF.modelsKP Z)) ω zero ω := (ZF.aleph_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mpr rfl
    exact ⟨ZF.aleph_isCardinal Z (kp_pair_l (ZF.modelsKP Z)) wc (ow.mem hj) ja,
      grows zero j oz (ow.mem hj) zj ω a zeroValue ja⟩
  refine ⟨e, fn, ⟨⟨⟨ow, fn.1, fn.2.1⟩, fun _ _ _ entry => (uncountable entry).1.1⟩, ?_⟩,
    fun _ _ => uncountable⟩
  intro i _ j hj ij a b ia jb
  obtain_dep ⟨_, i', hi', nextI, left⟩ := (read i a).mp ia
  obtain_dep ⟨_, j', hj', nextJ, right⟩ := (read j b).mp jb
  have step : M.mem i' j' :=
    ordinal_down_l (ZF.modelsKP Z) (ow.mem hi') (ow.mem hj') (b := j)
      (fun x hx => ((nextI x).mp hx).elim
        (fun xi => (ow.mem hj).transitive i ij x xi)
        (fun eq => (Z.1.eq_of_same_members x i eq).symm ▸ ij))
      nextJ.predecessor_mem
  exact grows i' j' (ow.mem hi') (ow.mem hj') step a b left right

/-- 比较同一高度的两个实际 Jensen 实现。序数枚举的初段大小界给出公共
    递增列，沿这列的内部任意有限前缀读取两个实数中的全部码位。 -/
theoremₛ sharp4L_pure_real_unique_l
    {ω ell κ X₀ X₁ c₀ c₁ R₀ R₁ B₀ B₁ u₀ u₁ H₀ H₁ f₀ f₁ D₀ D₁ : M.Domain}
    (hw : M.IsOmega ω) (alephω : M.IsAlephNumber (kp_pair_l (ZF.modelsKP Z)) ω ω ell)
    (below : M.MemberSubset ell κ)
    (level₀ : Jh_value_d κ X₀) (level₁ : Jh_value_d κ X₁)
    (source₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ R₀) (source₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ X₁ R₁)
    (sub₀ : M.MemberSubset H₀ X₀) (sub₁ : M.MemberSubset H₁ X₁)
    (point₀ : M.mem u₀ X₀) (point₁ : M.mem u₁ X₁)
    (ind₀ : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X₀ B₀ u₀ H₀)
    (ind₁ : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ X₁ B₁ u₁ H₁)
    (real₀ : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X₀ R₀ H₀ D₀)
    (real₁ : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X₁ R₁ H₁ D₁)
    (fn₀ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₀ κ H₀) (fn₁ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₁ κ H₁)
    (normal₀ : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) f₀ κ) (normal₁ : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) f₁ κ)
    (size₀ : ∀ β a ν, M.IsLimitOrdinal β → M.PairMember (kp_pair_l (ZF.modelsKP Z)) β a f₀ →
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ν →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a ν)
    (size₁ : ∀ β a ν, M.IsLimitOrdinal β → M.PairMember (kp_pair_l (ZF.modelsKP Z)) β a f₁ →
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ν →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a ν) :
    D₀ = D₁ := by
  have levelEq := jh_value_unique_l (ZF.models_kpi_l Z) level₀ level₁
  subst X₁
  obtain ⟨codeEq, relationEq⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 source₀ source₁
  subst c₁
  subst R₁
  obtain_dep ⟨e, fn, inc, cardinals⟩ := sharp_cardinal_omega_sequence_l Z hw alephω below
  obtainₛ A, range := ⟪ranₛ(e)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have window : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω A := ⟨fn.1, fn.2.1, fun i hi =>
    (fn.2.2 i hi).imp fun a ai => ⟨(range a).mpr ⟨i, ai.2⟩, ai.2⟩⟩
  have in₀ : M.MemberSubset A H₀ := by
    intro a ha
    obtain ⟨i, ia⟩ := (range a).mp ha
    exact fn₀.output_mem_of_pairMember
      (sharp_uncountable_coordinate_fixed_l Z hw fn₀ normal₀ size₀
        (cardinals i a ia) (fn.output_mem_of_pairMember ia))
  have in₁ : M.MemberSubset A H₁ := by
    intro a ha
    obtain ⟨i, ia⟩ := (range a).mp ha
    exact fn₁.output_mem_of_pairMember
      (sharp_uncountable_coordinate_fixed_l Z hw fn₁ normal₁ size₁
        (cardinals i a ia) (fn.output_mem_of_pairMember ia))
  have left := real₀.window_l Z hw source₀.1 sub₀ point₀ ind₀ in₀ window inc
  have right := real₁.window_l Z hw source₁.1 sub₁ point₁ ind₁ in₁ window inc
  exact Sharp_pure_real_d.unique_l Z left right

end YesMetaZFC.SetTheory.InnerModel
