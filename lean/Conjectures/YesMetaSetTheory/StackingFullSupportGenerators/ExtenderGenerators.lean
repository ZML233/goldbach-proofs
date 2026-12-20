import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCritical
import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderOrdinalImage
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 全长 Jensen 扩张子的生成元

一个固定界以下的坐标只有少于长度那么多的函数值。取该值集以外的
最小序数。若它能由更小坐标产生，复合两个原层函数就会把它送回该值集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
set_predicate Je_ordinal_values_d / je_ordinal_values_m (κ X j β η) in M using ext :=
  ⟪∃ ξ ∈ β, Je_ordinal_image_d(κ, X, j, ξ, η)⟫

variable (ext : Extensional M) in
set_predicate Je_generator_d / je_generator_m (κ X lam j η) in M using ext :=
  ⟪η ∈ lam ∧ (Formula.satisfies_extensionalEq_iff_eq(η, κ) ∨ κ ∈ η) ∧
    ¬ Je_ordinal_values_d(κ, X, j, η, η)⟫

/-- 把界 β 以下的全部实际函数值收集进一个内部集合。
    以 κ 方块的幂集控制原层函数，再用 β 控制坐标。 -/
theoremₛ je_ordinal_values_small_l (Z : M.Models ZF)
    {ω κ X lam Y j β : M.Domain}
    (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (hw : M.IsOmega ω) (ωlam : M.mem ω lam) (κlam : M.mem κ lam)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) lam)
    (βlam : M.mem β lam) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ R μ, M.mem μ lam ∧ M.CardinalLessOrEqual I R μ ∧
      ∀ η, M.mem η R ↔ M.mem η lam ∧ Je_ordinal_values_d κ X j β η := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have olam := strong.1.1
  obtain_dep ⟨ν, νlam, inf, κν, _⟩ := ZF.common_cardinal_l I Z olam ωlam κlam κlam
  obtainₛ Q, square := ⟪κ × κ⟫ using I
  obtainₛ P, power := ⟪𝒫(Q)⟫
  obtain_dep ⟨u, ulam, pu⟩ :=
    ZF.strong_power_bound_l I Z strong νlam (ZF.infinite_product_l I Z hw inf κν κν square) power
  obtainₛ C, space := ⟪κ ⟶ κ⟫ using I
  obtainₛ S, source := ⟪f ∈ C | f ∈ X⟫
  have fnSpace f : M.mem f S ↔ Fn0_d κ κ f ∧ M.mem f X :=
    (source f).trans (and_congr ((space f).trans ⟨fn0_of_function_l k, fn0_function_l k⟩) Iff.rfl)
  have sub : M.MemberSubset S P := by
    intro f fS
    apply (power f).mpr
    intro p hp
    obtain ⟨x, xκ, y, yκ, pair⟩ := ((fnSpace f).mp fS).1.1 p hp
    exact (square p).mpr ⟨x, xκ, y, yκ, pair⟩
  obtain ⟨a, aSP⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨b, bPu⟩ := pu
  obtain_dep ⟨μ, μlam, infμ, uμ, βμ⟩ := ZF.common_cardinal_l I Z olam ωlam ulam βlam
  obtain ⟨c, cuμ⟩ := uμ
  have Sμ : M.CardinalLessOrEqual I S μ := by
    obtain ⟨v, av⟩ := ZF.exists_compositionInjection Z I aSP bPu
    exact ZF.exists_compositionInjection Z I av cuμ
  obtainₛ D, product := ⟪S × β⟫ using I
  have bound := ZF.infinite_product_l I Z hw infμ Sμ βμ product
  obtainₛ Eval, graph, spec := ⟪t ∈ D ↦ η ∈ lam |
    ∃ f ∈ S, ∃ ξ ∈ β, kpair0_sat_l(t, f, ξ) ∧
      ∃ g, rd_entry0_sat_l(f, g, j) ∧ rd_entry0_sat_l(ξ, η, g)⟫ using I
  case total =>
    intro t tD
    obtain_dep ⟨f, fS, ξ, ξβ, tag⟩ := (product t).mp tD
    obtain ⟨ff, fX⟩ := (fnSpace f).mp fS
    obtain_dep ⟨g, _, fg⟩ := s.inject.1.2.2 f fX
    obtain_dep ⟨η, _, hit⟩ := (s.function_l Z fg ff).2.1 ξ (olam.transitive β βlam ξ ξβ)
    exact ⟨η, f, fS, ξ, ξβ, tag, g, fg, hit⟩
  case unique =>
    intro t _ η η' h h'
    obtain_dep ⟨f, fS, ξ, _, tag, g, fg, hit⟩ := h
    obtain_dep ⟨f', _, ξ', _, tag', g', fg', hit'⟩ := h'
    obtain ⟨sameF, sameI⟩ := kpair_injective_l M tag tag'
    subst f' ξ'
    have sameG := s.inject.1.1.2 f g g' fg fg'
    subst g'
    exact (fn0_function_l k (s.function_l Z fg ((fnSpace f).mp fS).1)).1.2 ξ η η' hit hit'
  case bound =>
    rintro _ _ _ ⟨f, fS, ξ, _, _, g, fg, hit⟩
    exact ((s.function_l Z fg ((fnSpace f).mp fS).1).bound_l hit).2
  obtainₛ R, range := ⟪ranₛ(Eval)⟫
  have graphR : M.IsSetFunctionFromTo I Eval D R := by
    refine ⟨graph.1, graph.2.1, ?_⟩
    intro t tD
    obtain_dep ⟨η, _, hit⟩ := graph.2.2 t tD
    exact ⟨η, (range η).mpr ⟨t, hit⟩, hit⟩
  have onto : M.IsSetSurjectiveOnto I Eval D R := by
    intro η ηR
    obtain ⟨t, hit⟩ := (range η).mp ηR
    exact ⟨t, graph.input_mem_of_pairMember hit, hit⟩
  refine ⟨R, μ, μlam, ZF.ordinal_image_bound_l I Z (olam.mem μlam) bound graphR onto, ?_⟩
  intro η
  constructor
  · intro ηR
    obtain ⟨t, hit⟩ := (range η).mp ηR
    obtain_dep ⟨_, f, fS, ξ, ξβ, _, g, fg, value⟩ := (spec t η).mp hit
    obtain ⟨ff, fX⟩ := (fnSpace f).mp fS
    exact ⟨graph.output_mem_of_pairMember hit, ξ, ξβ, f, fX, ff, g, fg, value⟩
  · rintro ⟨_, ξ, ξβ, f, fX, ff, g, fg, value⟩
    have fS := (fnSpace f).mpr ⟨ff, fX⟩
    obtain ⟨t, tag⟩ := I.total f ξ
    have tD := (product t).mpr ⟨f, fS, ξ, ξβ, tag⟩
    exact (range η).mpr ⟨t, (spec t η).mpr ⟨tD, f, fS, ξ, ξβ, tag, g, fg, value⟩⟩

/-- 在强极限的全长处，每个有界坐标集合都遗漏一个真正的生成元。
    找到的生成元严格高于任给的 β 和临界点。 -/
theoremₛ je_generator_above_l (Z : M.Models ZF)
    {ω κ X lam Y j β : M.Domain}
    (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (hw : M.IsOmega ω) (ωlam : M.mem ω lam) (κlam : M.mem κ lam)
    (limit : M.IsLimitOrdinal lam)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) lam)
    (βlam : M.mem β lam) :
    ∃ η, M.mem β η ∧ Je_generator_d κ X lam j η := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨a, maximum⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 limit.1 βlam κlam
  have alam := maximum.mem βlam κlam
  obtain_dep ⟨α, αlam, aα⟩ := limit.2.2 a alam
  have oα := limit.1.mem αlam
  have βα : M.mem β α :=
    maximum.left_mem_or_eq.elim (oα.transitive a aα β) (fun eq => eq.symm ▸ aα)
  have κα : M.mem κ α :=
    maximum.right_mem_or_eq.elim (oα.transitive a aα κ) (fun eq => eq.symm ▸ aα)
  obtain_dep ⟨R, μ, μlam, small, read⟩ := je_ordinal_values_small_l Z s hw ωlam κlam strong αlam
  have missing : ∃ η, M.mem η lam ∧ ¬ M.mem η R := by
    apply Classical.byContradiction
    intro absent
    have sub : M.MemberSubset lam R := by
      intro η ηlam
      apply Classical.byContradiction
      intro no
      exact absent ⟨η, ηlam, no⟩
    obtain ⟨f, ff⟩ := ZF.exists_inclusionInjection Z I sub
    obtain ⟨g, gg⟩ := small
    exact ZF.cardinal_not_le_member_l I Z strong.1 μlam
      (ZF.exists_compositionInjection Z I ff gg)
  obtainₛ C, separated := ⟪x ∈ lam | x ∉ R⟫
  obtain ⟨x, xlam, no⟩ := missing
  obtain_dep ⟨η, ηC, least⟩ :=
    limit.1.least_eq_l Z.1 (fun v vC => ((separated v).mp vC).1)
      ⟨x, (separated x).mpr ⟨xlam, no⟩⟩
  obtain ⟨ηlam, absent⟩ := (separated η).mp ηC
  have prior i (iη : M.mem i η) : M.mem i R := by
    apply Classical.byContradiction
    intro miss
    have ilam := limit.1.transitive η ηlam i iη
    have iC := (separated i).mpr ⟨ilam, miss⟩
    rcases least i iC with same | ηi
    · subst i
      exact limit.1.wellOrder.linear.irrefl η ηlam iη
    · exact limit.1.wellOrder.linear.irrefl η ηlam
        (limit.1.wellOrder.linear.trans η ηlam i ilam η ηlam ηi iη)
  have covers i (iα : M.mem i α) : M.mem i R := by
    have ilam := limit.1.transitive α αlam i iα
    obtain_dep ⟨p, ⟨fp, P, pp, ii⟩, _⟩ := s.identity_l Z ilam
    exact (read i).mpr ⟨ilam, i, iα, p, s.inject.1.input_mem_of_pairMember pp, fp, P, pp, ii⟩
  have before : M.MemberSubset α η := by
    rcases limit.1.compare_eq_l Z.1 αlam ηlam with eq | lt | gt
    · subst η
      exact fun _ h => h
    · exact (limit.1.mem ηlam).transitive α lt
    · exact (absent (covers η gt)).elim
  refine ⟨η, before β βα, ηlam, Or.inr (before κ κα), ?_⟩
  rintro ⟨i, iη, hit⟩
  obtain_dep ⟨_, ξ, ξα, first⟩ := (read i).mp (prior i iη)
  exact absent ((read η).mpr ⟨ηlam, ξ, ξα, s.ordinal_image_trans_l Z first hit⟩)

/-- 由同一全长坍塌读取一个真实的共尾生成元集。描述中的 f 和坐标
    都是模型内部对象，并通过坍塌的实际求值图读取。 -/
theoremₛ stacking_full_support_generators_l (Z : M.Models ZF)
    {ω κ X lam Y j A G T F : M.Domain} {P : M.Domain → Prop} {Q : M.Domain}
    (long : Dj_real_d (ZF.modelsKP Z) κ X lam lam Y j A G T F)
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (ωlam : M.mem ω lam) (κlam : M.mem κ lam)
    (limit : M.IsLimitOrdinal lam)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) lam)
    (pool : Dj_stock_d κ A G P) (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (inside : M.MemberSubset κ A)
    (admissible : ∀ f, M.mem f X → Fn0_d κ κ f → P f) :
    ∃ E, M.IsCofinalSubset E lam ∧ ∀ η, M.mem η E ↔
      M.mem η lam ∧ (η = κ ∨ M.mem κ η) ∧
        ¬ ∃ ξ, M.mem ξ η ∧ ∃ f, M.mem f G ∧ Dj_realize_d F f ξ η := by
  let s := long.toDj_ext_d.toDj_frame_d
  obtain_dep ⟨d, dg, ident⟩ := pool.identity_l Z inside
  have coordinates := long.coordinates_l Z pool sq cq full (fun _ _ _ _ _ h => h) dg ident oκ limit.1
  have represented f (fX : M.mem f X) (ff : Fn0_d κ κ f) : M.mem f G :=
    (pool.read f).mpr ⟨ff.mono_target_l inside, admissible f fX ff⟩
  obtainₛ E, separated := ⟪η ∈ lam | Je_generator_d(κ, X, lam, j, η)⟫
  have read η : M.mem η E ↔ Je_generator_d κ X lam j η :=
    (separated η).trans ⟨And.right, fun gen => ⟨gen.1, gen⟩⟩
  refine ⟨E, ⟨limit, fun η h => ((read η).mp h).1, ?_⟩, ?_⟩
  · intro β
    constructor
    · intro βlam
      obtain_dep ⟨η, βη, gen⟩ := je_generator_above_l Z s hw ωlam κlam limit strong βlam
      exact ⟨η, (read η).mpr gen, βη⟩
    · rintro ⟨η, ηE, βη⟩
      exact limit.1.transitive η ((read η).mp ηE).1 β βη
  · intro η
    by_cases ηlam : M.mem η lam
    · refine (read η).trans (and_congr_right fun _ => and_congr_right fun _ => not_congr ?_)
      exact exists_congr fun ξ => and_congr_right fun ξη =>
        long.ordinal_image_iff_realize_l Z dg ident coordinates represented
          (limit.1.transitive η ηlam ξ ξη) ηlam
    · exact iff_of_false (fun h => ηlam ((read η).mp h).1) (fun h => ηlam h.1)

end YesMetaZFC.SetTheory.InnerModel
