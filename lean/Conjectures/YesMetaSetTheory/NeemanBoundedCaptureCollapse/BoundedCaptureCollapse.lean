import Conjectures.YesMetaSetTheory.NeemanBoundedCaptureCollapse.BoundedCaptureTransport
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # Neeman 4.3.9(A) 的捕获表回拉

把壳中的原表沿实际坍塌图拉回传递载体。共同低段固定投影值；
目标捕获的定义域约束及唯一性反射到小表，因而可逐条件读回坍塌后的值。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ it_capture_collapse_l {ω c d X R Y S j B f T A O z F P W D : M.Domain}
    {H : M.Domain → Prop}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (collapse : Mc_iso_d B X f) (reverse : ∀ x y, Rd_entry_d x y j ↔ Rd_entry_d y x f)
    (tT : M.TransitiveSet T) (contains : M.MemberSubset T B) (below : M.MemberSubset P T)
    (projection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F A P) (hW : M.mem W B)
    (dd : Rd_entry_d D D j) (point : ∀ x, M.mem x D → Rd_entry_d x x j)
    (stronger : It_capture_monotone_d A O z F W)
    (bound : ∀ p, H p → ∀ x y, It_capture_graph_at_d F W x y p → M.mem x D)
    (single : ∀ p, H p → ∀ x y v, It_capture_graph_at_d F W x y p →
      It_capture_graph_at_d F W x v p → y = v) :
    ∃ U, M.mem U X ∧ Rd_entry_d W U f ∧ It_capture_monotone_d A O z F U ∧
      ∀ p, H p → ∀ x y', It_capture_graph_at_d F W x y' p ↔
        ∃ y, Rd_entry_d y' y f ∧ It_capture_graph_at_d F U x y p := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨U, hU, wu⟩ := collapse.function.2.1 W hW
  have uw := (reverse U W).mpr wu
  have low a (ha : M.mem a P) : Rd_entry_d a a j := by
    have haT := below a ha
    obtain_dep ⟨b, _, ab⟩ := collapse.function.2.1 a (contains a haT)
    have eq := mc_fixed_transitive_l K tT contains haT (collapse.toMc_map_d.canonical_l K tx ab)
    exact (reverse a a).mpr (eq.symm ▸ ab)
  have forward {p x y} (row : It_capture_graph_at_d F U x y p) :
      ∃ x' y', Rd_entry_d x x' j ∧ Rd_entry_d y y' j ∧ It_capture_graph_at_d F W x' y' p := by
    obtain_dep ⟨a, pa, hit⟩ := row
    obtain_dep ⟨hx, hy⟩ := it_capture_slice_mem_l tx hU hit
    obtain_dep ⟨x', _, xx⟩ := map.1.1.2.2 x hx
    obtain_dep ⟨y', _, yy⟩ := map.1.1.2.2 y hy
    have aa := low a (projection.output_mem_of_pairMember pa)
    exact ⟨x', y', xx, yy, a, pa, (it_capture_slice_move_l Z hw tx ty mx my map uw xx yy aa).mp hit⟩
  have smallBound p (hp : H p) x y (row : It_capture_graph_at_d F U x y p) : M.mem x D := by
    obtain_dep ⟨x', y', xx, _, hit⟩ := forward row
    exact (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx my xx dd).mpr (bound p hp x' y' hit)
  have smallSingle p (hp : H p) x y v (row : It_capture_graph_at_d F U x y p)
      (row' : It_capture_graph_at_d F U x v p) : y = v := by
    obtain_dep ⟨x₁, y', xx₁, yy, hit⟩ := forward row
    obtain_dep ⟨x₂, v', xx₂, vv, hit'⟩ := forward row'
    have eq := map.1.1.1.2 x x₁ x₂ xx₁ xx₂
    subst x₂
    exact map.1.2 y v v' ((single p hp x₁ y' v' hit hit') ▸ yy) vv
  have rows := it_capture_graph_move_l Z hw tx ty mx my map projection low uw dd point smallBound smallSingle
  refine ⟨U, hU, wu, (it_capture_monotone_move_l Z hw tx ty mx my map projection low uw).mpr stronger, ?_⟩
  intro p hp x y'
  exact (rows p hp x y').trans (exists_congr fun y => and_congr (reverse y y') Iff.rfl)

end YesMetaZFC.SetTheory.LargeCardinal
