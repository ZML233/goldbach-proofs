import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderFactorGraph
import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCutpointClosure
import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCardinalCoordinates
import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCoordinateValue

/-! # 因子映射在截取界上的值

共同的恒等代表逐点固定短支撑。两次坍塌取同一个常值 κ 代表，
它在短图中得到 α，在长图中得到扩张长度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}}

namespace Dj_real_d

/-- 用同一代表族比较两次实际坍塌，得到截取界及其下各序数的因子图条目。 -/
theoremₛ support_factor_ordinals_l (Z : M.Models ZF)
    {κ X lam α Y j A G V F T H e : M.Domain} {P : M.Domain → Prop} {Q B : M.Domain}
    (short : Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F)
    (long : Dj_real_d (ZF.modelsKP Z) κ X lam lam Y j A G T H)
    (read : ∀ x y, Rd_entry_d x y e ↔ Je_common_value_d α G F H x y)
    (pool : Dj_stock_d κ A G P)
    (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (cover : P B) (atB : M.MemberSubset A B) (κA : M.mem κ A)
    (inside : M.MemberSubset κ A)
    (oκ : M.IsOrdinal κ) (oα : M.IsOrdinal α) (olam : M.IsOrdinal lam)
    (close : Dj_closed_d lam j α) :
    (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ e) ∧ Rd_entry_d α lam e := by
  obtain_dep ⟨d, dg, id⟩ := pool.identity_l Z inside
  have longClosed : Dj_closed_d lam j lam := fun _ _ _ _ _ hit => hit
  have lo := short.coordinates_l Z pool sq cq full close dg id oκ oα
  have hi := long.coordinates_l Z pool sq cq full longClosed dg id oκ olam
  refine ⟨fun ξ ξα => (read ξ ξ).mpr ⟨d, dg, ξ, ξα, lo ξ ξα, hi ξ (short.sub ξ ξα)⟩, ?_⟩
  obtain_dep ⟨f, fg, cf⟩ := pool.constant_l Z cover atB pool.index κA
  obtain_dep ⟨η, ηα⟩ := short.ne
  let a : Dj_term_m G α := ⟨f, η, fg, ηα⟩
  let b : Dj_term_m G lam := ⟨f, η, fg, short.sub η ηα⟩
  obtain_dep ⟨x, _, fx⟩ := short.value_l Z a
  obtain_dep ⟨y, _, fy⟩ := long.value_l Z b
  have ex := short.constant_critical_value_l Z dg id fg cf lo pool sq cq full close ηα fx
  have ey := long.constant_critical_value_l Z dg id fg cf hi pool sq cq full longClosed b.index fy
  exact (read α lam).mpr ⟨f, fg, η, ηα, ex ▸ fx, ey ▸ fy⟩

end Dj_real_d

/-- 真切点给出实际的短坍塌和因子图，因子图固定其下的点并移动切点。 -/
theoremₛ je_jensen_short_factor_l {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (image : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {ν κ : N.Domain} {ω U a X lam Y j A G T H α : M.Domain}
    {P : M.Domain → Prop} {Q B : M.Domain}
    (wn : N.IsOmega ν) (card : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) ν κ)
    (keep : ∀ g, M.mem g X → ∃ f, e f = g)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lev : Ja_value_d U a X)
    (long : Dj_real_d (ZF.modelsKP Z) (e κ) X lam lam Y j A G T H)
    (olam : M.IsOrdinal lam) (cut : Je_cutpoint_d X (e κ) lam j α) (ne : ∃ ξ, M.mem ξ α)
    (pool : Dj_stock_d (e κ) A G P) (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q (e κ) (e κ))
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (cover : P B) (atB : M.MemberSubset A B) (κA : M.mem (e κ) A)
    (inside : M.MemberSubset (e κ) A) :
    ∃ V F k, Dj_real_d (ZF.modelsKP Z) (e κ) X lam α Y j A G V F ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k V T ∧
      (∀ x y, Rd_entry_d x y k ↔ Je_common_value_d α G F H x y) ∧
      (∀ x x' y y', Rd_entry_d x y k → Rd_entry_d x' y' k → (M.mem x x' ↔ M.mem y y')) ∧
      (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ k) ∧ Rd_entry_d α lam k := by
  let s : Dj_frame_d (ZF.modelsKP Z) (e κ) X lam Y j := long.toDj_ext_d.toDj_frame_d
  have oκ := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj image).mp card.1.1
  have joint := je_jensen_source_cutpoint_directed_l Z W e inj image wn card keep hw oa lev s olam cut
  have close := je_cutpoint_fiber_closed_l Z s olam cut
  obtain_dep ⟨V,F,k,short,fn,read,mem⟩ := long.short_factor_l Z (olam.transitive α cut.1) ne joint
  have agreed := short.support_factor_ordinals_l Z long read pool sq cq full cover atB κA
    inside oκ (olam.mem cut.1) olam close
  exact ⟨V,F,k,short,fn,read,mem,agreed⟩

end YesMetaZFC.SetTheory.InnerModel
