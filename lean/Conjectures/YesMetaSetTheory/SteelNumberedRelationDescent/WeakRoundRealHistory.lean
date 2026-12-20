import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.RootedPosition
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRoundPredicateHistory

/-! # 根实码给出内部可数性，并随弱局史的隶属 reduct 保留 -/
namespace YesMetaZFC.SetTheory.Descriptive

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用替代收集原根实码的成员坐标，构造根载体到内部自然数的实际单射。 -/
theorem Rc_read_d.root_countable_l {ω w X : M.Domain} (code : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X ω := by
  obtainₛ f, fn, read := ⟪x ∈ X ↦ t ∈ ω | Rc_numbered_member_d(ω, w, X, t, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    exact code.numbered_member_l Z hx
  case unique =>
    intro x _ t s tx sx
    exact (tx.coordinate_eq_l Z sx).mpr rfl
  case bound =>
    intro x t _ tx
    exact tx.1
  refine ⟨f, fn, ?_⟩
  intro x y t xt yt
  exact (((read x t).mp xt).2.coordinate_eq_l Z ((read y t).mp yt).2).mp rfl

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 带谓词局史忘掉标记后，稳定轮次的纯隶属载体仍由同一原实码编号。 -/
theorem it_weak_pred_stable_history_rooted_reduct_l {ω n H E : M.Domain}
    (play : It_weak_pred_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H)
    (rooted : ∀ i c d f X A R, M.mem i ω → (n = i ∨ M.mem n i) →
      It_weak_round_entry_d H i c d f → Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R →
      ∃ w, Rd_entry_d i w E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X) :
    ∃ H', It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H' ∧
      ∀ i c d f X R, M.mem i ω → (n = i ∨ M.mem n i) →
        It_weak_round_entry_d H' i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R →
        ∃ w, Rd_entry_d i w E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X := by
  obtain ⟨H', pure, read⟩ := it_weak_pred_stable_history_reduct_l Z play
  refine ⟨H', pure, ?_⟩
  rintro i c d f X R iω later ⟨s, entry, tuple⟩ model
  rcases ((read i s).mp entry).2 with ⟨_, t, it, red⟩ | ⟨before, _⟩
  · obtain ⟨c₀, d₀, f₀, X₀, A, R₀, Y, B, S, a, U, b, V, row, source, _, clean, _, pack⟩ := red
    obtain ⟨sourceEq, targetEq, mapEq⟩ := Rd_triple_d.unique_l pack tuple
    subst a b f₀
    obtain ⟨carrierEq, relationEq⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) clean.1 model
    subst X₀ U
    exact rooted i c₀ d₀ f X A R₀ iω later ⟨t, it, row⟩ source
  · exact (before later).elim

end YesMetaZFC.SetTheory.LargeCardinal
