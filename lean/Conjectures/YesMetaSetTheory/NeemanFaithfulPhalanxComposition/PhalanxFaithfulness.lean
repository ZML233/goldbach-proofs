import Conjectures.YesMetaSetTheory.NeemanFaithfulPhalanxComposition.PhalanxComposition

/-! # 完全忠实的逐节点复合

沿第一个嵌入传输“是截点的后继基数”的内部公式及其相对秩层。
第二个嵌入的完全忠实性应用在这个中间模型内部计算的秩层上。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ It_cardinal_successor_d.map_l {ω c d X R Y S f ρ ρ' ν ν'}
    (hω : M.IsOmega ω) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f) (ρimage : Rd_entry_d ρ ρ' f) (νimage : Rd_entry_d ν ν' f)
    (successor : It_cardinal_successor_d X ρ ν) : It_cardinal_successor_d Y ρ' ν' := by
  obtain_dep ⟨hρ, hν, holds⟩ := successor
  have hρ' := map.1.1.output_mem_of_pairMember ρimage
  have hν' := map.1.1.output_mem_of_pairMember νimage
  let nx : Nonempty {x // M.mem x X} := ⟨⟨ρ, hρ⟩⟩
  let ny : Nonempty {x // M.mem x Y} := ⟨⟨ρ', hρ'⟩⟩
  let sourceEnv : Env (rt_model_l X nx) 2 :=
    ⟨Fin.cases ⟨ν, hν⟩ (fun _ => ⟨ρ, hρ⟩), fun _ => ⟨ρ, hρ⟩⟩
  let targetEnv : Env (rt_model_l Y ny) 2 :=
    ⟨Fin.cases ⟨ν', hν'⟩ (fun _ => ⟨ρ', hρ'⟩), fun _ => ⟨ρ', hρ'⟩⟩
  obtainₛ e, he := ⟪∅[M]⟫
  have transport := spred_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω ⟨c, R, d, S, mx.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) he,
    my.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) he, map⟩ nx ny
    (Formula.isCardinalSuccessor kpair_convention_l .newest (.bound 1))
    (by simp -implicitDefEqProofs) sourceEnv targetEnv (Fin.cases νimage (fun _ => ρimage))
  exact ⟨hρ', hν', transport.mp holds⟩

/-- 复合保留中间模型所解释的后继基数秩界，输出可供复制读取的实际复合图。 -/
theoremₛ It_phalanx_embedding_d.compose_completely_faithful_l {ω α length Q H Q' H' Q'' H'' P S}
    (hω : M.IsOmega ω)
    (source : It_phalanx_d Z α length Q H) (middle : It_phalanx_d Z α length Q' H')
    (target : It_phalanx_d Z α length Q'' H'')
    (left : It_phalanx_embedding_d Z ω length Q H Q' H' P)
    (right : It_phalanx_embedding_d Z ω length Q' H' Q'' H'' S)
    (faithfulLeft : It_phalanx_completely_faithful_d Z Q H P)
    (faithfulRight : It_phalanx_completely_faithful_d Z Q' H' S) :
    ∃ C, It_phalanx_embedding_d Z ω length Q H Q'' H'' C ∧
      It_phalanx_completely_faithful_d Z Q H C ∧
      ∀ i h, Rd_entry_d i h C ↔ ∃ f g, Rd_entry_d i f P ∧ Rd_entry_d i g S ∧ It_comp_d f g h := by
  obtain_dep ⟨C, result, reads⟩ := left.compose_l Z hω source middle target right
  refine ⟨C, result, ⟨faithfulLeft.levels, ?_⟩, reads⟩
  intro i j a X R ρ ν V h k ij row mx hρ successor hV rank hi hj x hx
  obtain_dep ⟨f, g, hf, hg, cmp⟩ := (reads i h).mp hi
  obtain_dep ⟨f', g', hf', hg', cmp'⟩ := (reads j k).mp hj
  obtain_dep ⟨y, xy, xy'⟩ :=
    faithfulLeft.agree i j a X R ρ ν V f f' ij row mx hρ successor hV rank hf hf' x hx
  obtain_dep ⟨b, Y, U, row', my, ty⟩ := middle.model_l Z ((left.domain i).mpr ⟨f, hf⟩)
  obtain_dep ⟨X₀, R₀, mx₀, tx⟩ := source.models i a row
  obtain_dep ⟨eqX, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx₀.1 mx.1
  subst X₀ R₀
  have map := left.elementary i a b X R Y U f row row' mx my hf
  obtain_dep ⟨ρ', hρ'⟩ := (middle.cuts.domain i).mp ((source.cuts.domain i).mpr ⟨ρ, hρ⟩)
  have ρimage := left.cut i ρ ρ' f hρ hρ' hf
  have νmem : M.mem ν X := by
    obtain_dep ⟨_, hν, _⟩ := successor
    exact hν
  obtain_dep ⟨ν', _, νimage⟩ := map.1.1.2.2 ν νmem
  obtain_dep ⟨V', hV', Vimage⟩ := map.1.1.2.2 V hV
  have successor' := successor.map_l Z hω mx my map ρimage νimage
  have rank' := (map.hierarchy_l Z hω tx ty mx my νimage Vimage).mp rank
  have hy := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my xy Vimage).mp hx
  obtain_dep ⟨z, yz, yz'⟩ :=
    faithfulRight.agree i j b Y U ρ' ν' V' g g' ij row' my hρ' successor' hV' rank' hg hg' y hy
  exact ⟨z, (cmp.2 x z).mpr ⟨y, xy, yz⟩, (cmp'.2 x z).mpr ⟨y, xy', yz'⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
