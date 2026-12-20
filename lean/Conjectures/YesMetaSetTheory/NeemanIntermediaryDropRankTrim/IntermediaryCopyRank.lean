import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryRankImage
import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryDropRank

/-! # 严格下降处的截取复制方块

限制第 8 轮图 15 的两条复制边。两处目标截取由同一个原切片的像确定，
复合保持原直达图的限制。原超幂边方块可在缩小后的标签层内直接使用。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 图 15 的旧常值方块限制到原后继的较小秩层。雏形 φ 使用传递坍塌后的实际壳。 -/
theoremₛ it_intermediary_slice_square_l
    {V W j r φ j' π π' : M.Domain}
    (short : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) r j V) (copy : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) π' π W)
    (square : ∀ x x' y y', Rd_entry_d x x' φ → Rd_entry_d x y r → Rd_entry_d x' y' j' →
      Rd_entry_d y y' π) :
    ∀ x x' y y', M.mem x V → M.mem y W →
      Rd_entry_d x x' φ → Rd_entry_d x y j → Rd_entry_d x' y' j' → Rd_entry_d y y' π' := by
  intro x x' y y' hx hy xx' xy x'y'
  exact (copy.2 y y').mpr ⟨hy, square x x' y y' xx' ((short.2 x y).mpr ⟨hx, xy⟩) x'y'⟩

/-- 把两条实际复制嵌入同时截取。目标标签由各自的复制图计算，直达图是原复合图的同域限制。 -/
theoremₛ it_intermediary_copy_rank_l
    {ω K B R c W Q a θ α N S d P T e π τ σ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K B R) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R)
    (hα : M.mem α B) (hW : M.mem W B) (θW : M.mem θ W)
    (rank : Vr_d B α W) (sum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α θ ω) (slice : Smem_d (kp_pair_l (ZF.modelsKP Z)) a W Q)
    (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N S) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) e P T)
    (transN : M.TransitiveSet N) (transP : M.TransitiveSet P)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d B N π) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e N P τ)
    (triangle : It_comp_d π τ σ) :
    ∃ χ ψ α₁ α₂ W₁ W₂ b₁ R₁ b₂ R₂ π' τ' σ',
      Rd_entry_d θ χ π ∧ Rd_entry_d χ ψ τ ∧ Rd_entry_d θ ψ σ ∧
      M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α₁ χ ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α₂ ψ ω ∧
      Vr_d N α₁ W₁ ∧ Vr_d P α₂ W₂ ∧ M.mem W₁ N ∧ M.mem W₂ P ∧
      M.mem χ W₁ ∧ M.mem ψ W₂ ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b₁ W₁ R₁ ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b₂ W₂ R₂ ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) π' π W ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) τ' τ W₁ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ' σ W ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b₁ W W₁ π' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ b₂ W₁ W₂ τ' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b₂ W W₂ σ' ∧ It_comp_d π' τ' σ' := by
  obtain_dep ⟨K₁, source₁⟩ := (it_source_mem_l Z root source).image_mem_l Z root.1 middle transN left
  obtain_dep ⟨K₂, source₂⟩ := (it_source_mem_l Z middle source₁).image_mem_l Z middle.1 target transP right
  obtain_dep ⟨χ, α₁, W₁, b₁, R₁, π', θχ, _, _, sum₁, hα₁, hW₁, χW₁, rank₁, slice₁, cut₁, left'⟩ :=
    it_intermediary_rank_image_l Z source source₁ root middle left hα hW θW rank sum slice
  obtain_dep ⟨ψ, α₂, W₂, b₂, R₂, τ', χψ, _, _, sum₂, _, hW₂, ψW₂, rank₂, slice₂, cut₂, right'⟩ :=
    it_intermediary_rank_image_l Z source₁ source₂ middle target right hα₁ hW₁ χW₁ rank₁ sum₁ slice₁
  obtainₛ σ', cut := ⟪σ ↾ W⟫ using (kp_pair_l (ZF.modelsKP Z))
  have comp : It_comp_d π' τ' σ' := by
    refine ⟨cut.1, fun x z => ⟨?_, ?_⟩⟩
    · intro xz
      obtain ⟨hx, xz⟩ := (cut.2 x z).mp xz
      obtain ⟨y, xy, yz⟩ := (triangle.2 x z).mp xz
      have xy' := (cut₁.2 x y).mpr ⟨hx, xy⟩
      exact ⟨y, xy', (cut₂.2 y z).mpr ⟨left'.1.1.output_mem_of_pairMember xy', yz⟩⟩
    · rintro ⟨y, xy, yz⟩
      obtain ⟨hx, xy⟩ := (cut₁.2 x y).mp xy
      exact (cut.2 x z).mpr ⟨hx, (triangle.2 x z).mpr ⟨y, xy, ((cut₂.2 y z).mp yz).2⟩⟩
  obtain_dep ⟨h, direct, equation⟩ := it_comp_elementary_l Z left' right'
  have eq := equation.unique_l Z.1 comp
  subst h
  exact ⟨χ, ψ, α₁, α₂, W₁, W₂, b₁, R₁, b₂, R₂, π', τ', σ',
    θχ, χψ, (triangle.2 θ ψ).mpr ⟨χ, θχ, χψ⟩,
    sum₁, sum₂, rank₁, rank₂, hW₁, hW₂, χW₁, ψW₂, slice₁, slice₂,
    cut₁, cut₂, cut, left', right', direct, comp⟩

end YesMetaZFC.SetTheory.LargeCardinal
