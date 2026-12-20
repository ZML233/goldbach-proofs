import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor

/-! # 共尾子图上的复制腿扩展到整枝

把共尾子图上的实际嵌入腿沿树嵌入复合。交换律使复合图与上方相关阶段
的选取无关，替代公理一次收集所有复合图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate It_cofinal_leg_d / it_cofinal_leg_m (G P i h) in M using Z.1 :=
  ⟪∃ j f g, it_map_sat_l(G, i, j, f) ∧ rd_entry0_sat_l(j, g, P) ∧
    it_comp_sat_l(f, g, h)⟫

/-- 每个枝上顶点经任一在它上方的相关阶段映到共同目标。收集到的整枝
腿保持原有相关阶段的腿，并与源树所有枝上箭头交换。 -/
theoremₛ It_branch_d.complete_cofinal_legs_l {ω α T Q G B C d N W P}
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) (branch : It_branch_d α T B)
    (inside : M.MemberSubset C B)
    (above : ∀ i, M.mem i B → ∃ j, M.mem j C ∧ Rd_entry_d i j T)
    (legs : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω C Q G d N W P) :
    ∃ P', It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P' ∧
      ∀ i f, Rd_entry_d i f P → Rd_entry_d i f P' := by
  have compose {i j f g a X R} (edge : It_map_d G i j f) (leg : Rd_entry_d j g P)
      (row : Rd_entry_d i a Q) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X R) :
      ∃ h, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d X N h ∧ It_comp_d f g h := by
    have hj := (diagram.order.bound i j (diagram.map_bound_l Z edge)).2
    obtain_dep ⟨b, Y, V, rb, my⟩ := diagram.model_l Z hj
    exact it_comp_elementary_l Z (diagram.elementary i j f a X R b Y V edge row rb model my)
      (legs.elementary j g b Y V leg rb my)
  have aligns {i j k f g u v h l : M.Domain}
      (fij : It_map_d G i j f) (gik : It_map_d G i k g) (jk : Rd_entry_d j k T)
      (uj : Rd_entry_d j u P) (vk : Rd_entry_d k v P)
      (hf : It_comp_d f u h) (hg : It_comp_d g v l) : h = l := by
    obtain_dep ⟨p, pjk⟩ := diagram.map_l Z jk
    obtain_dep ⟨a, X, S, ra, mx⟩ := diagram.model_l Z
      (diagram.order.bound i j (diagram.map_bound_l Z fij)).1
    obtain_dep ⟨b, Y, U, rb, my⟩ := diagram.model_l Z (diagram.order.bound j k jk).1
    obtain_dep ⟨c, V, R, rc, mv⟩ := diagram.model_l Z (diagram.order.bound j k jk).2
    have step := diagram.elementary j k p b Y U c V R pjk rb rc my mv
    have up := legs.elementary j u b Y U uj rb my
    have vp := legs.elementary k v c V R vk rc mv
    obtain_dep ⟨h₀, hm, hc⟩ := compose fij uj ra mx
    obtain_dep ⟨l₀, lm, lc⟩ := compose gik vk ra mx
    have he := hf.unique_l Z.1 hc
    have le := hg.unique_l Z.1 lc
    subst h₀ l₀
    have value_agrees x z (xz : Rd_entry_d x z h) : Rd_entry_d x z l := by
      obtain_dep ⟨y, xy, yz⟩ := (hf.2 x z).mp xz
      obtain_dep ⟨w, hw, yw⟩ := step.1.1.2.2 y (up.1.1.input_mem_of_pairMember yz)
      obtain_dep ⟨z', _, wz⟩ := vp.1.1.2.2 w hw
      have eq := up.1.1.1.2 y z' z (legs.commute j k p u v pjk uj vk y w z' yw wz) yz
      exact (hg.2 x z).mpr ⟨w, diagram.comp i j k f p g fij pjk gik x y w xy yw, eq ▸ wz⟩
    have entries x z : Rd_entry_d x z h ↔ Rd_entry_d x z l := by
      refine ⟨value_agrees x z, ?_⟩
      intro xz
      obtain_dep ⟨z', _, xz'⟩ := hm.1.1.2.2 x (lm.1.1.input_mem_of_pairMember xz)
      exact lm.1.1.1.2 x z' z (value_agrees x z' xz') xz ▸ xz'
    exact (show It_comp_d g v h from ⟨hf.1, fun x z => (entries x z).trans (hg.2 x z)⟩).unique_l Z.1 hg
  obtainₛ A, hs, P', completed, values := ⟪i ∈ B ↦ h | It_cofinal_leg_d(G, P, i, h)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨j, hj, ij⟩ := above i hi
    obtain_dep ⟨f, hf⟩ := diagram.map_l Z ij
    obtain_dep ⟨g, hg⟩ := (legs.domain j).mp hj
    obtain_dep ⟨a, X, R, ha, mx⟩ := diagram.model_l Z (branch.subset i hi)
    obtain_dep ⟨h, _, cmp⟩ := compose hf hg ha mx
    exact ⟨h, j, f, g, hf, hg, cmp⟩
  case unique =>
    intro i _ h l hh hl
    obtain_dep ⟨j, f, u, hf, hu, hcomp⟩ := hh
    obtain_dep ⟨k, g, v, hg, hv, lcomp⟩ := hl
    have hj := inside j ((legs.domain j).mpr ⟨u, hu⟩)
    have hk := inside k ((legs.domain k).mpr ⟨v, hv⟩)
    rcases branch.chain j k hj hk with jk | kj
    · exact aligns hf hg jk hu hv hcomp lcomp
    · exact (aligns hg hf kj hv hu lcomp hcomp).symm
  have typed i h a X R (ih : Rd_entry_d i h P') (row : Rd_entry_d i a Q)
      (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X R) : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d X N h := by
    obtain_dep ⟨_, j, f, g, hf, hg, cmp⟩ := (values i h).mp ih
    obtain_dep ⟨h', map, cmp'⟩ := compose hf hg row model
    exact (cmp.unique_l Z.1 cmp').symm ▸ map
  refine ⟨P', ⟨legs.model, completed.1, completed.2.1, typed, ?_⟩, ?_⟩
  · intro i j f u v hf hu hv x y z xy yz
    obtain_dep ⟨_, k, g, w, hg, hw, cmp⟩ := (values j v).mp hv
    have ij := diagram.map_bound_l Z hf
    have jk := diagram.map_bound_l Z hg
    obtain_dep ⟨l, hl⟩ := diagram.map_l Z (diagram.order.trans i j k ij jk)
    have hi := (completed.2.1 i).mpr ⟨u, hu⟩
    obtain_dep ⟨a, X, R, ha, mx⟩ := diagram.model_l Z (branch.subset i hi)
    obtain_dep ⟨u', _, comp'⟩ := compose hl hw ha mx
    have hu' := (values i u').mpr ⟨hi, k, l, w, hl, hw, comp'⟩
    obtain_dep ⟨t, yt, tz⟩ := (cmp.2 y z).mp yz
    have xz := (comp'.2 x z).mpr ⟨t, diagram.comp i j k f g l hf hg hl x y t xy yt, tz⟩
    exact completed.1.2 i u' u hu' hu ▸ xz
  · intro i u hu
    have hi := inside i ((legs.domain i).mpr ⟨u, hu⟩)
    have hiα := branch.subset i hi
    obtain_dep ⟨f, hf⟩ := diagram.map_l Z (diagram.order.refl i hiα)
    obtain_dep ⟨a, X, R, ha, mx⟩ := diagram.model_l Z hiα
    have map := legs.elementary i u a X R hu ha mx
    have ident := diagram.elementary i i f a X R a X R hf ha ha mx mx
    have cmp : It_comp_d f u u := by
      refine ⟨map.1.1.1.1, fun x y => ⟨?_, ?_⟩⟩
      · intro xy
        obtain_dep ⟨t, _, xt⟩ := ident.1.1.2.2 x (map.1.1.input_mem_of_pairMember xy)
        exact ⟨t, xt, diagram.identity i f hf x t xt ▸ xy⟩
      · rintro ⟨t, xt, ty⟩
        exact (diagram.identity i f hf x t xt).symm ▸ ty
    exact (values i u).mpr ⟨hi, i, f, u, hf, hu, cmp⟩

end YesMetaZFC.SetTheory.LargeCardinal
