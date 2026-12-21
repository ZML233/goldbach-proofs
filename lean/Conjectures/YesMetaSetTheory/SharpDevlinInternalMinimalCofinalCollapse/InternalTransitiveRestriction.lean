import YesMetaZFC.Model.SetTheory.Embedding.Relative
import YesMetaZFC.Model.SetTheory.Internal.RelativizationCorrect

/-! # 原内部初等图在传递子层上的限制 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原图将一个传递子层送往其像时，限制图继承全部内部初等性。
    两个外层赋值在同一支撑外坐标分别放入原子层和像子层。 -/
theoremₛ Smap_d.transitive_restrict_internal_l {ω b B R u U S π X Y c d R₀ S₀}
    (hw : M.IsOmega ω) (bt : M.TransitiveSet B) (ut : M.TransitiveSet U)
    (pa : Smem_d (kp_pair_l (ZF.modelsKP Z)) b B R) (pb : Smem_d (kp_pair_l (ZF.modelsKP Z)) u U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b u B U π)
    (xy : Rd_entry_d X Y π) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S₀) :
    ∃ j, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j ∧ ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Rd_entry_d x y π := by
  have XB := map.1.1.input_mem_of_pairMember xy
  have YU := map.1.1.output_mem_of_pairMember xy
  have subX : M.MemberSubset X B := bt X XB
  have subY : M.MemberSubset Y U := ut Y YU
  obtain_dep ⟨f, left, fread⟩ := rr_layer_mem_l (kp_pair_l (ZF.modelsKP Z)) Z pa bt XB xt
  obtain_dep ⟨g, right, gread⟩ := rr_layer_mem_l (kp_pair_l (ZF.modelsKP Z)) Z pb ut YU yt
  obtain_dep ⟨j, fn, jread⟩ := map.layer_map_l Z hw pa.1 pb.1 left right xy
  have graph x y : Rd_entry_d x y j ↔ M.mem x X ∧ Rd_entry_d x y π := by
    rw [jread]
    refine and_congr_right fun hx => ⟨?_, ?_⟩
    · rintro ⟨a, b, xa, ab, yb⟩
      obtain rfl := ((fread x a).mp xa).2
      obtain rfl := ((gread y b).mp yb).2
      exact ab
    · intro edge
      have hy := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw pa pb edge xy).mp hx
      exact ⟨x, y, (fread x x).mpr ⟨hx, rfl⟩, edge, (gread y y).mpr ⟨hy, rfl⟩⟩
  obtain_dep ⟨C, codes⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  obtainₛ E, spaceX := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D, spaceY := ⟪ω ⟶ Y⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ E', spaceB := ⟪ω ⟶ B⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D', spaceU := ⟪ω ⟶ U⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨j, ⟨fn, C, codes, fun a h k ha hh hk assign => ?_⟩, graph⟩
  obtain_dep ⟨n, F, r, code, program, root⟩ := (codes a).mp ha
  have form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r := ⟨code, program, root⟩
  obtain_dep ⟨i, m, G, T, hi, bound, translation⟩ := sr_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hw program
  obtain_dep ⟨s, hs, rs⟩ := translation.map.2.2 r root
  obtain_dep ⟨p, updateX, hp⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hh.mono_target_l (kp_pair_l (ZF.modelsKP Z)) subX) hi XB
  obtain_dep ⟨q, updateY, hq⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hk.mono_target_l (kp_pair_l (ZF.modelsKP Z)) subY) hi YU
  have transported : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω π p q := by
    intro v hv x y vx edge
    rcases (updateX.2 v x).mp vx with ⟨vi, xX⟩ | ⟨ne, old⟩
    · have yY := map.1.1.1.2 x y Y edge (xX.symm ▸ xy)
      exact (updateY.2 v y).mpr (.inl ⟨vi, yY⟩)
    · have localEdge := (graph x y).mpr ⟨hh.output_mem_of_pairMember old, edge⟩
      exact (updateY.2 v y).mpr (.inr ⟨ne, assign v hv x y old localEdge⟩)
  have leftContext := sr_context_l (kp_pair_l (ZF.modelsKP Z)) src pa subX XB spaceX spaceB
  have rightContext := sr_context_l (kp_pair_l (ZF.modelsKP Z)) dst pb subY YU spaceY spaceU
  have support := KP.mem_irrefl_d (ZF.modelsKP Z) i
  have leftTruth := translation.correct_l (kp_pair_l (ZF.modelsKP Z)) Z program bound leftContext root rs
    h p ((spaceX h).mpr hh) ((spaceB p).mpr hp)
    ((updateX.2 i X).mpr (.inl ⟨rfl, rfl⟩)) (updateX.agree_l (kp_pair_l (ZF.modelsKP Z)) support)
  have rightTruth := translation.correct_l (kp_pair_l (ZF.modelsKP Z)) Z program bound rightContext root rs
    k q ((spaceY k).mpr hk) ((spaceU q).mpr hq)
    ((updateY.2 i Y).mpr (.inl ⟨rfl, rfl⟩)) (updateY.agree_l (kp_pair_l (ZF.modelsKP Z)) support)
  have upper := map.ssat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 pa.1 pb.1 translation.program hs spaceB spaceU
    ((spaceB p).mpr hp) ((spaceU q).mpr hq) transported
  exact (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 src.1 form spaceX).trans
    (leftTruth.trans (upper.trans (rightTruth.symm.trans (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 dst.1 form spaceY).symm)))

end YesMetaZFC.SetTheory.Internal
