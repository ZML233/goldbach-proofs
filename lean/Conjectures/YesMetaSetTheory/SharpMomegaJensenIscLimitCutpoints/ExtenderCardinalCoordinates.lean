import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderJensenCoordinates
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 源模型的基数性保证全方块枚举

若规范枚举把源模型的无限基数单射到较小序数的方块，则该图能在
源模型内读回。对方块再取较小的基数界，得到违反初始性的实际单射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

private theoremₛ je_ordinal_square_small_l (Z : M.Models ZF) {ω κ t Q : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω κ)
    (tk : M.mem t κ) (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q t t) :
    ∃ b, M.mem b κ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Q b := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) card.1.1 with eq | wk | kw
  · subst κ
    exact ZF.cartesianSquare_bounded_in_omega Z I hw tk sq
  · obtain_dep ⟨μ, mk, inf, tm, _⟩ := ZF.common_cardinal_l I Z card.1.1 wk tk tk
    exact ⟨μ, mk, ZF.infinite_product_l I Z hw inf tm tm sq⟩
  · exact (ZF.cardinal_not_le_member_l I Z (ZF.omega_cardinal_l I Z hw) kw card.2).elim

private theoremₛ je_source_cardinal_no_square_l {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {ν κ : N.Domain} {X : M.Domain} (hw : N.IsOmega ν)
    (card : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) ν κ)
    (keep : ∀ g, M.mem g X → ∃ f, e f = g)
    (t U E : M.Domain) (tk : M.mem t (e κ)) (ex : M.mem E X)
    (square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) U t t) :
    ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) E (e κ) U := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  let I := kp_pair_l k
  let J := kp_pair_l l
  obtain_dep ⟨a, ak, rfl⟩ := (full κ t).mp tk
  obtain_dep ⟨f, rfl⟩ := keep E ex
  obtainₛ S, sq := ⟪a × a⟫ using J
  have moved : M.IsCartesianProduct I (e S) (e a) (e a) :=
    image_product_l (hEM := W.1) (hPM := KP.exists_pair l) (hEN := Z.1) (hPN := KP.exists_pair k)
      e inj full sq
  have eq : U = e S := Z.1.eq_of_same_members U (e S) fun p => (square p).trans (moved p).symm
  intro ambient
  have im : M.IsSetInjectionFromTo I (e f) (e κ) (e S) := eq ▸ ambient
  let φ : Formula 1 3 := co_inj0_m (.bound 0) (.bound 1) (.bound 2)
  let ρ : Env N 3 := ⟨Fin.cases κ (Fin.cases S (fun _ => f)), fun _ => κ⟩
  have readSource : Formula.satisfies ρ φ ↔ N.IsSetInjectionFromTo J f κ S :=
    (co_inj0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).trans (co_inj0_iff_l l)
  have readTarget : Formula.satisfies (image_env_l e ρ) φ ↔ M.IsSetInjectionFromTo I (e f) (e κ) (e S) := by
    simp only [φ, co_inj0_sat_l Z.1, co_inj0_iff_l k, eval_image_env_l] <;> rfl
  have transfer := delta0_image_l e inj full (show φ.IsDelta0 from co_inj0_delta_l ..) ρ
  have fn := readSource.mp (transfer.mpr (readTarget.mpr im))
  obtain_dep ⟨b, bk, g, gb⟩ := je_ordinal_square_small_l W hw card ak sq
  exact ZF.cardinal_not_le_member_l J W card.1 bk (ZF.exists_compositionInjection W J fn gb)

/-- 切点的共同投影只要求 κ 在包含原层元素的传递源模型中为无限基数。 -/
theoremₛ je_jensen_source_cutpoint_directed_l {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {ν κ : N.Domain} {ω A a X lam Y j α : M.Domain}
    (wn : N.IsOmega ν) (card : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) ν κ)
    (keep : ∀ g, M.mem g X → ∃ f, e f = g)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lev : Ja_value_d A a X)
    (s : Dj_frame_d (ZF.modelsKP Z) (e κ) X lam Y j)
    (olam : M.IsOrdinal lam) (cut : Je_cutpoint_d X (e κ) lam j α) :
    Dj_directed_d (e κ) α j := by
  let l := ZF.modelsKP W
  let J := kp_pair_l l
  have limN := ZF.infiniteCardinal_isLimitOrdinal W J wn (ZF.omega_cardinal_l J W wn) card
  have lim := (KP.kp_limit_image_l l (ZF.modelsKP Z) e inj full).mp limN
  exact je_jensen_cutpoint_directed_l Z hw oa lev lim s olam cut
    (je_source_cardinal_no_square_l Z W e inj full wn card keep)

end YesMetaZFC.SetTheory.InnerModel
