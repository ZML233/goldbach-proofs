import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.FullSupportLengthLayer
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.FullSupportFixedPiece
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.FullSupportPredicate

/-! # 全长坍塌与栈像有相同的被动初段

全长因子固定高度 λ 的 Jensen 层及其中每个元素。诱导扩张子谓词在
该层上的截迹就是栈像的实际截迹，也是主嵌入给出的源截迹像。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- For the same full-support collapse, the passive layer of height λ and
its extender predicate cut are identified in both the collapse and the
image stack by the actual principal and factor graphs. -/
theoremₛ stacking_full_support_length_prefix_l
    {ω κ lam A B j E E' a G D V R T F p h : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j) (hw : M.IsOmega ω)
    (κlim : M.IsLimitOrdinal κ) (olam : M.IsOrdinal lam)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (cutImage : ∀ ⦃U W C C'⦄, Rd_entry_d U W j → Rd_entry_d C C' j →
      Ra_cut_d E U C → Ra_cut_d E' W C')
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (fn : Fn0_d D B V) (collapse : Wc_map_d D R T F)
    (real : Dj_real_d (ZF.modelsKP Z) κ A lam lam B j A G T F)
    (main : Dj_principal_d κ lam A G T F p)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h T B)
    (member : ∀ x y u v, Rd_entry_d x u h → Rd_entry_d y v h → (M.mem x y ↔ M.mem u v))
    (factor : ∀ x y, Rd_entry_d x y h ↔ ∃ t, M.mem t D ∧ Rd_entry_d t x F ∧ Rd_entry_d t y V)
    (eval : ∀ t y, Rd_entry_d t y V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧
      KPair_d M t f ξ ∧ ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ y g)
    (compose : It_comp_d p h j) :
    ∃ b b' U W C C' P, M.IsOrdinal b ∧ M.IsOrdinal b' ∧ Ja_value_d E b U ∧ Ra_height_d κ U ∧
      Ja_value_d E' b' W ∧ Ja_value_d P b' W ∧ Ra_height_d lam W ∧
      Dj_ext_predicate_d lam G T F j E P ∧
      Ra_cut_d E U C ∧ Ra_cut_d E' W C' ∧ Ra_cut_d P W C' ∧
      M.mem W T ∧ Rd_entry_d U W p ∧ Rd_entry_d C C' p ∧
      Rd_entry_d W W h ∧ Rd_entry_d C' C' h ∧
      ∀ x, M.mem x W → Rd_entry_d x x h ∧ (M.mem x P ↔ M.mem x E') := by
  let L := ZF.models_kpi_l Z
  obtain_dep ⟨b, b', U, W, C, C', ob, ob', low, height, image, height', uw, cc, cut, cut', small⟩ :=
    stacking_length_layer_image_l Z map hw κlim olam oa lev cutImage
  obtain_dep ⟨_, fix, ww, puw⟩ := stacking_full_support_fixed_piece_l Z map oa lev pool
    fn collapse inj member factor eval compose uw (ja_value_trans_l L low) small
  obtain_dep ⟨P, marked, mark, pcuts⟩ :=
    stacking_full_support_predicate_factor_l Z map oa lev cutImage pool real main factor eval
  have agrees x (hx : M.mem x W) : M.mem x P ↔ M.mem x E' := mark x x (fix x hx)
  have pcut : Ra_cut_d P W C' := ra_cut_iff_l.mpr fun x =>
    ((ra_cut_iff_l.mp cut') x).trans (and_congr_right fun hx => (agrees x hx).symm)
  have low' := ja_value_congr_l L ob' image (fun x hx => (agrees x hx).symm)
  obtain_dep ⟨Q, cq, qc'⟩ := (compose.2 C C').mp cc
  have same : Q = C' := ra_cut_unique_l Z.1 (pcuts U W C Q puw cq cut) pcut
  exact ⟨b, b', U, W, C, C', P, ob, ob', low, height, image, low', height', marked,
    cut, cut', pcut, inj.1.input_mem_of_pairMember ww, puw, same ▸ cq, ww, same ▸ qc',
    fun x hx => ⟨fix x hx, agrees x hx⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
