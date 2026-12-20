import Conjectures.YesMetaSetTheory.NeemanFaithfulPhalanxComposition.Phalanx

/-! # Phalanx 嵌入的实际逐节点复合

序列的定义域及图值由有界分离和替代给出。截点秩层随较早节点的
初等图传到中间 phalanx，在那里用第二张图的低段一致性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate It_phalanx_comp_row_d / it_phalanx_comp_row_m (P S i h) in M using Z.1 :=
  ⟪∃ f g, rd_entry0_sat_l(i, f, P) ∧ rd_entry0_sat_l(i, g, S) ∧ it_comp_sat_l(f, g, h)⟫

/-- 复合图的每一行精确为同一指标两张原图的复合。 -/
theoremₛ It_phalanx_embedding_d.compose_l {ω α length Q H Q' H' Q'' H'' P S}
    (hω : M.IsOmega ω)
    (source : It_phalanx_d Z α length Q H) (middle : It_phalanx_d Z α length Q' H')
    (target : It_phalanx_d Z α length Q'' H'')
    (left : It_phalanx_embedding_d Z ω length Q H Q' H' P)
    (right : It_phalanx_embedding_d Z ω length Q' H' Q'' H'' S) :
    ∃ C, It_phalanx_embedding_d Z ω length Q H Q'' H'' C ∧
      ∀ i h, Rd_entry_d i h C ↔ ∃ f g, Rd_entry_d i f P ∧ Rd_entry_d i g S ∧ It_comp_d f g h := by
  obtainₛ D, V, C, graph, reads := ⟪i ∈ length ↦ h | It_phalanx_comp_row_d(P, S, i, h)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨a, X, R, row, mx, _⟩ := source.model_l Z hi
    obtain_dep ⟨b, Y, U, row', my, _⟩ := middle.model_l Z hi
    obtain_dep ⟨c, W, T, row'', mw, _⟩ := target.model_l Z hi
    obtain_dep ⟨f, hf⟩ := (left.domain i).mp hi
    obtain_dep ⟨g, hg⟩ := (right.domain i).mp hi
    obtain_dep ⟨h, _, cmp⟩ := it_comp_elementary_l Z (left.elementary i a b X R Y U f row row' mx my hf)
      (right.elementary i b c Y U W T g row' row'' my mw hg)
    exact ⟨h, f, g, hf, hg, cmp⟩
  case unique =>
    intro i _ h k first second
    obtain_dep ⟨f, g, hf, hg, cmp⟩ := first
    obtain_dep ⟨f', g', hf', hg', cmp'⟩ := second
    have eqf := left.function.2 i f f' hf hf'
    have eqg := right.function.2 i g g' hg hg'
    subst f' g'
    exact cmp.unique_l Z.1 cmp'
  have read i h : Rd_entry_d i h C ↔
      ∃ f g, Rd_entry_d i f P ∧ Rd_entry_d i g S ∧ It_comp_d f g h :=
    (reads i h).trans ⟨And.right, fun hrow => by
      obtain_dep ⟨f, g, hf, hg, cmp⟩ := hrow
      exact ⟨(left.domain i).mpr ⟨f, hf⟩, f, g, hf, hg, cmp⟩⟩
  refine ⟨C, ⟨graph.1, graph.2.1, ?_, ?_, ?_⟩, read⟩
  · intro i a c X R W T h row row'' mx mw hh
    obtain_dep ⟨f, g, hf, hg, cmp⟩ := (read i h).mp hh
    obtain_dep ⟨b, Y, U, row', my, _⟩ := middle.model_l Z ((left.domain i).mpr ⟨f, hf⟩)
    obtain_dep ⟨k, hk, cmp'⟩ := it_comp_elementary_l Z (left.elementary i a b X R Y U f row row' mx my hf)
      (right.elementary i b c Y U W T g row' row'' my mw hg)
    exact cmp'.unique_l Z.1 cmp ▸ hk
  · intro i ρ σ h hρ hσ hh
    obtain_dep ⟨f, g, hf, hg, cmp⟩ := (read i h).mp hh
    obtain_dep ⟨ρ', hρ'⟩ := (middle.cuts.domain i).mp ((source.cuts.domain i).mpr ⟨ρ, hρ⟩)
    exact (cmp.2 ρ σ).mpr ⟨ρ', left.cut i ρ ρ' f hρ hρ' hf, right.cut i ρ' σ g hρ' hσ hg⟩
  · intro i j a X R ρ V h k ij row mx hρ hV rank hi hj x hx
    obtain_dep ⟨f, g, hf, hg, cmp⟩ := (read i h).mp hi
    obtain_dep ⟨f', g', hf', hg', cmp'⟩ := (read j k).mp hj
    obtain_dep ⟨y, xy, xy'⟩ := left.agree i j a X R ρ V f f' ij row mx hρ hV rank hf hf' x hx
    have hiLength := (left.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨b, Y, U, row', my, ty⟩ := middle.model_l Z hiLength
    obtain_dep ⟨X₀, R₀, mx₀, tx⟩ := source.models i a row
    obtain_dep ⟨eqX, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx₀.1 mx.1
    subst X₀ R₀
    have map := left.elementary i a b X R Y U f row row' mx my hf
    obtain_dep ⟨ρ', hρ'⟩ := (middle.cuts.domain i).mp ((source.cuts.domain i).mpr ⟨ρ, hρ⟩)
    have ρimage := left.cut i ρ ρ' f hρ hρ' hf
    obtain_dep ⟨V', hV', Vimage⟩ := map.1.1.2.2 V hV
    have rank' := (map.hierarchy_l Z hω tx ty mx my ρimage Vimage).mp rank
    have inRank : M.mem y V' ∨ y = ρ' := by
      rcases hx with hx | hx
      · exact Or.inl ((map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my xy Vimage).mp hx)
      · have atCut : Rd_entry_d ρ y f := hx ▸ xy
        exact Or.inr (map.1.1.1.2 ρ y ρ' atCut ρimage)
    obtain_dep ⟨z, yz, yz'⟩ :=
      right.agree i j b Y U ρ' V' g g' ij row' my hρ' hV' rank' hg hg' y inRank
    exact ⟨z, (cmp.2 x z).mpr ⟨y, xy, yz⟩, (cmp'.2 x z).mpr ⟨y, xy', yz'⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
