import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryRankImage
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # 截取后的中介交换方块

三个已有的限制图和原常值方块确定第四个限制图。两条路径在实际秩层上产生
同一个复合图。由此可把后继常值等式放入无换源尾段的复合证明。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ it_intermediary_rank_square_l
    {ω K K' X R Y S c d W W' A a B b C e D f
      p j k σ p₀ j₀ k₀ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (newMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y σ)
    (sourceCut : Smem_d (kp_pair_l (ZF.modelsKP Z)) b B W) (targetCut : Smem_d (kp_pair_l (ZF.modelsKP Z)) f D W')
    (old : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a e A C p₀)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b A B j₀) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e f C D k₀)
    (oldCut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) p₀ p A)
    (leftCut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) j₀ j A) (rightCut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) k₀ k C)
    (square : ∀ x t y v, Rd_entry_d x t p → Rd_entry_d x y j →
      Rd_entry_d t v k → Rd_entry_d y v σ)
    (ac : Rd_entry_d A C p) (ab : Rd_entry_d A B j) (cd : Rd_entry_d C D k) :
    ∃ σ₀ h, Rd_entry_d B D σ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ₀ σ B ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b f B D σ₀ ∧ It_comp_d j₀ σ₀ h ∧ It_comp_d p₀ k₀ h := by
  have bd := square A C B D ac ab cd
  have rel := ep_set_membership_l Z source target sourceModel targetModel newMap sourceCut targetCut bd
  obtain_dep ⟨σ₀, cut, elementary⟩ :=
    ep_set_restriction_l Z source target sourceModel targetModel newMap sourceCut.1 targetCut.1 bd rel
  obtain_dep ⟨h, diagonal, first⟩ := it_comp_elementary_l Z left elementary
  have common x (hx : M.mem x A) : ∃ t y v, Rd_entry_d x t p₀ ∧ Rd_entry_d x y j₀ ∧
      Rd_entry_d t v k₀ ∧ Rd_entry_d y v σ₀ := by
    obtain_dep ⟨t, _, xt⟩ := old.1.1.2.2 x hx
    obtain_dep ⟨y, hy, xy⟩ := left.1.1.2.2 x hx
    obtain_dep ⟨v, _, tv⟩ := right.1.1.2.2 t (old.1.1.output_mem_of_pairMember xt)
    have yv := square x t y v ((oldCut.2 x t).mp xt).2 ((leftCut.2 x y).mp xy).2
      ((rightCut.2 t v).mp tv).2
    exact ⟨t, y, v, xt, xy, tv, (cut.2 y v).mpr ⟨hy, yv⟩⟩
  refine ⟨σ₀, h, bd, cut, elementary, first, first.1, fun x v => ⟨?_, ?_⟩⟩
  · intro xv
    obtain_dep ⟨t, y, v', xt, xy, tv', yv'⟩ :=
      common x (diagonal.1.1.input_mem_of_pairMember xv)
    have eq := diagonal.1.1.1.2 x v' v ((first.2 x v').mpr ⟨y, xy, yv'⟩) xv
    exact ⟨t, xt, eq ▸ tv'⟩
  · rintro ⟨t, xt, tv⟩
    obtain_dep ⟨t', y, v', xt', xy, t'v', yv'⟩ := common x (old.1.1.input_mem_of_pairMember xt)
    have eqt := old.1.1.1.2 x t' t xt' xt
    have eqv := right.1.1.1.2 t v' v (eqt ▸ t'v') tv
    exact (first.2 x v).mpr ⟨y, xy, eqv ▸ yv'⟩

/-- 两个先后截取的图仍复合成原直达图在同一源切片上的限制。 -/
theoremₛ it_intermediary_rank_comp_l
    {ω A B C a b c f g h f₀ g₀ : M.Domain}
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b A B f₀) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b c B C g₀)
    (lf : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) f₀ f A) (rg : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) g₀ g B)
    (comp : It_comp_d f g h) :
    ∃ h₀, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) h₀ h A ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a c A C h₀ ∧ It_comp_d f₀ g₀ h₀ := by
  obtain_dep ⟨h₀, map, graph⟩ := it_comp_elementary_l Z left right
  refine ⟨h₀, ⟨graph.1, fun x z => ⟨?_, ?_⟩⟩, map, graph⟩
  · intro xz
    obtain_dep ⟨y, xy, yz⟩ := (graph.2 x z).mp xz
    obtain_dep ⟨hx, xy₀⟩ := (lf.2 x y).mp xy
    exact ⟨hx, (comp.2 x z).mpr ⟨y, xy₀, ((rg.2 y z).mp yz).2⟩⟩
  · rintro ⟨hx, xz⟩
    obtain_dep ⟨y, xy, yz⟩ := (comp.2 x z).mp xz
    have xy₀ := (lf.2 x y).mpr ⟨hx, xy⟩
    exact (graph.2 x z).mpr ⟨y, xy₀, (rg.2 y z).mpr ⟨left.1.1.output_mem_of_pairMember xy₀, yz⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
