import YesMetaZFC.SetTheory.Ideal.CardinalSquareTransfer
import YesMetaZFC.SetTheory.Ideal.ClubLimits

/-! # 贯穿的模型间绝对性与唯一性

给定一张相干序列图，贯穿条件沿传递成员嵌入保持和反射。不可数共尾度处，
两个贯穿在共同积点有相同的初段，因而相等。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel KP

universe u v

variable {M : Structure.{u}} {N : Structure.{v}}

/-- 把候选贯穿及每个积点处的图值送到外部模型，也能从外部读回这些见证。 -/
theorem oc_square_thread_image_iff_l (K : M.Models KP) (L : N.Models KP)
    (e : M.Domain → N.Domain) (hi : Function.Injective e)
    (he : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ν F D : M.Domain} (graph : M.IsSetRelation (kp_pair_l K) F) :
    Oc_square_thread_d (kp_pair_l L) (e ν) (e F) (e D) ↔
      Oc_square_thread_d (kp_pair_l K) ν F D := by
  have mem (x a : M.Domain) : N.mem (e x) (e a) ↔ M.mem x a := kp_mem_image_l e hi he
  constructor
  · rintro ⟨club, thread⟩
    refine ⟨(oc_club_transfer_l e hi he ν D).mp club, ?_⟩
    intro β βν acc
    obtain ⟨A, edge, cut⟩ := thread (e β) ((mem β ν).mpr βν)
      ((oc_acc_transfer_l e hi he D β).mpr acc)
    obtain ⟨b, C, eb, rfl, bC⟩ := kp_edge_reflect_l K L e hi he graph edge
    have hβ : β = b := hi eb
    subst b
    refine ⟨C, bC, fun x => ?_⟩
    exact (mem x C).symm.trans ((cut (e x)).trans (and_congr (mem x D) (mem x β)))
  · rintro ⟨club, thread⟩
    refine ⟨(oc_club_transfer_l e hi he ν D).mpr club, ?_⟩
    intro b bν acc
    obtain ⟨β, βν, rfl⟩ := (he ν b).mp bν
    obtain ⟨C, edge, cut⟩ := thread β βν ((oc_acc_transfer_l e hi he D β).mp acc)
    refine ⟨e C, kp_edge_image_l K L e hi he edge, fun y => ?_⟩
    constructor
    · intro yC
      obtain ⟨x, xC, rfl⟩ := (he C y).mp yC
      obtain ⟨xD, xβ⟩ := (cut x).mp xC
      exact ⟨(mem x D).mpr xD, (mem x β).mpr xβ⟩
    · rintro ⟨yD, yβ⟩
      obtain ⟨x, xD, rfl⟩ := (he D y).mp yD
      exact (mem x C).mpr ((cut x).mpr ⟨xD, (mem x β).mp yβ⟩)

/-- 序列图为函数时，一个共同初段已经决定其下方每一点的归属。 -/
theorem oc_square_thread_unique_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (Z : M.Models ZF) {ω κ ν F D E : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (cf : M.IsCofinality I κ ν)
    (graph : M.IsSetFunction I F) (td : Oc_square_thread_d I ν F D)
    (te : Oc_square_thread_d I ν F E) : D = E := by
  apply Z.1.eq_of_same_members D E
  intro x
  have agree (xν : M.mem x ν) : M.mem x D ↔ M.mem x E := by
    obtain ⟨β, βν, xβ, ad, ae⟩ := oc_common_acc_l I Z hw wk cf
      td.1.1.1 te.1.1.1 td.1.2 te.1.2 xν
    obtain ⟨A, βA, cutA⟩ := td.2 β βν ad
    obtain ⟨B, βB, cutB⟩ := te.2 β βν ae
    have same := graph.2 β A B βA βB
    rw [← same] at cutB
    exact ⟨fun xd => ((cutB x).mp ((cutA x).mpr ⟨xd, xβ⟩)).1,
      fun xe => ((cutA x).mp ((cutB x).mpr ⟨xe, xβ⟩)).1⟩
  exact ⟨fun xd => (agree (td.1.1.1 x xd)).mp xd, fun xe => (agree (te.1.1.1 x xe)).mpr xe⟩

/-- 外模型若保持不可数共尾度，已经存在的贯穿就是外模型中唯一的贯穿。 -/
theorem oc_square_thread_eq_image_l (K : M.Models KP) (Z : N.Models ZF)
    (e : M.Domain → N.Domain) (hi : Function.Injective e)
    (he : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ν F D : M.Domain} {ω κ E : N.Domain}
    (hw : N.IsOmega ω) (wk : N.mem ω κ)
    (cf : N.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ (e ν))
    (graph : M.IsSetFunction (kp_pair_l K) F)
    (td : Oc_square_thread_d (kp_pair_l K) ν F D)
    (te : Oc_square_thread_d (kp_pair_l (ZF.modelsKP Z)) (e ν) (e F) E) : E = e D :=
  oc_square_thread_unique_l (kp_pair_l (ZF.modelsKP Z)) Z hw wk cf
    (kp_function_image_l K (ZF.modelsKP Z) e hi he graph) te
    ((oc_square_thread_image_iff_l K (ZF.modelsKP Z) e hi he graph.1).mpr td)

end YesMetaZFC.SetTheory.Ideal
