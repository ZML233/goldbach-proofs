import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseCertification
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFragment

/-! # 截取定义 2.2 的实际坍塌认证图

从原算子 `F` 截到较小支撑。各行仍由同一个逆坍塌得到，
认证继续使用同一个闭壳及其遗传目标。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 在同一个原逆图上读取两次截取。 -/
theoremₛ stacking_collapse_fragment_rows_l
    {κ lam ξ Stack j F H : M.Domain}
    (sub : M.MemberSubset ξ lam) (frag : Je_fragment_d ξ F H)
    (rows : ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t z ↔ M.mem t y ∧ M.mem t lam) :
    ∀ x z, Rd_entry_d x z H ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ Ra_cut_d ξ y z := by
  let kp := ZF.modelsKP Z
  intro x z
  refine (frag.entry_l kp).trans ⟨?_, ?_⟩
  · rintro ⟨v, xv, cut⟩
    obtain_dep ⟨xStack, xκ, y, xy, long⟩ := (rows x v).mp xv
    refine ⟨xStack, xκ, y, xy, ra_cut_iff_l.mpr fun t => ?_⟩
    exact (ra_cut_iff_l.mp cut t).trans
      ⟨fun ⟨tv, tξ⟩ => ⟨((long t).mp tv).1, tξ⟩,
        fun ⟨ty, tξ⟩ => ⟨(long t).mpr ⟨ty, sub t tξ⟩, tξ⟩⟩
  · rintro ⟨xStack, xκ, y, xy, cut⟩
    obtain_dep ⟨v, long⟩ := KP.intersection_exists_d kp y lam
    refine ⟨v, (rows x v).mpr ⟨xStack, xκ, y, xy, long⟩, ra_cut_iff_l.mpr fun t => ?_⟩
    exact (ra_cut_iff_l.mp cut t).trans
      ⟨fun ⟨ty, tξ⟩ => ⟨(long t).mpr ⟨ty, sub t tξ⟩, tξ⟩,
        fun ⟨tv, tξ⟩ => ⟨((long t).mp tv).1, tξ⟩⟩

/-- 由原算子的实际长度截取继承定义 2.2 的见证。新图的 κ 行恰为短支撑。 -/
theoremₛ stacking_collapse_cert_2_2_truncate_l
    {ω κ γ lam ξ Stack E F D U : M.Domain}
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ lam Stack E F)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F D U) (short : ξ = lam ∨ M.mem ξ lam) :
    ∃ H, Je_fragment_d ξ F H ∧ Stacking_collapse_cert_2_2_d Z ω κ γ ξ Stack E H := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨len, regular, closed, binary, κγ, critical, χ, A, T, a, b, R, S, j, next,
    hT, trA, eA, edge, fixed, src, dst, map, closedA, domA, rows⟩ := cert
  have oγ := regular.isCardinal.1
  have olam : M.IsOrdinal lam := len.elim (fun eq => eq.symm ▸ oγ) (fun lt => oγ.mem lt)
  have sub : M.MemberSubset ξ lam := short.elim
    (fun eq => eq ▸ fun _ h => h) (fun lt => olam.transitive ξ lt)
  have len' : ξ = γ ∨ M.mem ξ γ := by
    rcases short with same | less
    · exact same.symm ▸ len
    · rcases len with same | lamγ
      · exact Or.inr (same ▸ less)
      · exact Or.inr (oγ.transitive lam lamγ ξ less)
  obtain_dep ⟨H, frag⟩ := Je_fragment_d.exists_l kp (fn0_of_function_l kp graph) ξ
  have read := stacking_collapse_fragment_rows_l Z sub frag rows
  have crit : Rd_entry_d κ ξ H := (frag.entry_l kp).mpr ⟨lam, critical,
    ra_cut_iff_l.mpr fun t => ⟨fun ht => ⟨sub t ht, ht⟩, And.right⟩⟩
  refine ⟨H, frag, len', regular, closed, binary, κγ, crit, χ, A, T, a, b, R, S, j, next,
    hT, trA, eA, edge, fixed, src, dst, map, closedA, domA, ?_⟩
  intro x z
  exact (read x z).trans (and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => ra_cut_iff_l)

end YesMetaZFC.SetTheory.InnerModel.Stacking
