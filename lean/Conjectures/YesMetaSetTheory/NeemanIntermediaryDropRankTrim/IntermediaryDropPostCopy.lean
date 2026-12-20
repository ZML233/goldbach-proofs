import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryCopyRank

/-! # 严格下降后继与图 15 的共同截取

同源同扩张子的超幂唯一性识别原树短边和复制构造的底边。
两条实际复制图及原常值方块随这个识别一起截取。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原树的短边和图 15 的源端超幂可以独立构造。截取后左方块的上边可用原树入边读取。 -/
theoremₛ it_intermediary_drop_postcopy_l
    {ω κ L F V A c K B R b K' B' R' b' W Q w θ α
      N S d P T e r r' j j₁ j₂ φ ψ π τ σ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K V A) (family : Em_source_d ω κ L V F)
    (base : Smem_d (kp_pair_l (ZF.modelsKP Z)) c V A) (bottom : Smem_d (kp_pair_l (ZF.modelsKP Z)) b B R)
    (short : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c b r) (rest : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) r j V)
    (bottomSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' B R)
    (copiedBottom : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' B' R') (copiedUltra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c b' r')
    (hα : M.mem α B) (hW : M.mem W B) (θW : M.mem θ W)
    (rank : Vr_d B α W) (sum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α θ ω) (slice : Smem_d (kp_pair_l (ZF.modelsKP Z)) w W Q)
    (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N S) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) e P T)
    (transN : M.TransitiveSet N) (transP : M.TransitiveSet P)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b' d B' N π) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e N P τ)
    (triangle : It_comp_d π τ σ)
    (leftSquare : ∀ x x' y y', Rd_entry_d x x' φ → Rd_entry_d x y r' →
      Rd_entry_d x' y' j₁ → Rd_entry_d y y' π)
    (rightSquare : ∀ x x' y y', Rd_entry_d x x' ψ → Rd_entry_d x y j₁ →
      Rd_entry_d x' y' j₂ → Rd_entry_d y y' τ) :
    B = B' ∧ b = b' ∧ r = r' ∧
    ∃ χ η α₁ α₂ W₁ W₂ b₁ R₁ b₂ R₂ π' τ' σ',
      Rd_entry_d θ χ π ∧ Rd_entry_d χ η τ ∧ Rd_entry_d θ η σ ∧
      M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α₁ χ ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α₂ η ω ∧
      Vr_d N α₁ W₁ ∧ Vr_d P α₂ W₂ ∧ M.mem W₁ N ∧ M.mem W₂ P ∧
      M.mem χ W₁ ∧ M.mem η W₂ ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b₁ W₁ R₁ ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b₂ W₂ R₂ ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) π' π W ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) τ' τ W₁ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ' σ W ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω w b₁ W W₁ π' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ b₂ W₁ W₂ τ' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω w b₂ W W₂ σ' ∧ It_comp_d π' τ' σ' ∧
      (∀ x x' y y', M.mem x V → M.mem y W → Rd_entry_d x x' φ →
        Rd_entry_d x y j → Rd_entry_d x' y' j₁ → Rd_entry_d y y' π') ∧
      (∀ x x' y y', M.mem y W₁ → Rd_entry_d x x' ψ →
        Rd_entry_d x y j₁ → Rd_entry_d x' y' j₂ → Rd_entry_d y y' τ') := by
  obtain_dep ⟨eqB, eqb, eqr⟩ := it_ultra_unique_l Z source family base bottom copiedBottom short copiedUltra
  subst B' b' r'
  obtain_dep ⟨χ, η, α₁, α₂, W₁, W₂, b₁, R₁, b₂, R₂, π', τ', σ',
    θχ, χη, θη, sum₁, sum₂, rank₁, rank₂, hW₁, hW₂, χW₁, ηW₂,
    slice₁, slice₂, cut₁, cut₂, cut, left', right', direct, comp⟩ :=
    it_intermediary_copy_rank_l Z bottomSource bottom hα hW θW rank sum slice
      middle target transN transP left right triangle
  refine ⟨rfl, rfl, rfl, χ, η, α₁, α₂, W₁, W₂, b₁, R₁, b₂, R₂, π', τ', σ',
    θχ, χη, θη, sum₁, sum₂, rank₁, rank₂, hW₁, hW₂, χW₁, ηW₂,
    slice₁, slice₂, cut₁, cut₂, cut, left', right', direct, comp,
    it_intermediary_slice_square_l Z rest cut₁ leftSquare, ?_⟩
  intro x x' y y' hy xx' xy x'y'
  exact (cut₂.2 y y').mpr ⟨hy, rightSquare x x' y y' xx' xy x'y'⟩

end YesMetaZFC.SetTheory.LargeCardinal
