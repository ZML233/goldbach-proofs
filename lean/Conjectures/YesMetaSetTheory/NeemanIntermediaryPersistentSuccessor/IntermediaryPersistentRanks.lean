import Conjectures.YesMetaSetTheory.NeemanIntermediaryPersistentSuccessor.IntermediaryRankSquare
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # 标签保持时的三个后继秩层

先沿原入边及旧复制腿的实际图像确定秩层。两条常值方块识别这些秩层
同时是新复制腿的图像，给出图 14 右半边所需的交换式。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ it_intermediary_persistent_ranks_l
    {ω K X R x Y S y V T v P U p N W n M₂ R₂ m
      A Q a θ θ' α j j₁ j₂ π τ π' τ' σ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (modelX : Smem_d (kp_pair_l (ZF.modelsKP Z)) x X R) (modelY : Smem_d (kp_pair_l (ZF.modelsKP Z)) y Y S) (modelV : Smem_d (kp_pair_l (ZF.modelsKP Z)) v V T)
    (modelP : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P U) (modelN : Smem_d (kp_pair_l (ZF.modelsKP Z)) n N W) (modelM₂ : Smem_d (kp_pair_l (ZF.modelsKP Z)) m M₂ R₂)
    (transY : M.TransitiveSet Y) (transV : M.TransitiveSet V)
    (transP : M.TransitiveSet P) (transN : M.TransitiveSet N) (transM₂ : M.TransitiveSet M₂)
    (topLeft : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω x y X Y π) (topRight : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω y v Y V τ)
    (downLeft : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω x p X P j) (downMiddle : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω y n Y N j₁)
    (downRight : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω v m V M₂ j₂)
    (bottomLeft : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p n P N π') (bottomRight : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω n m N M₂ τ')
    (leftSquare : ∀ x t y v, Rd_entry_d x t π → Rd_entry_d x y j →
      Rd_entry_d t v j₁ → Rd_entry_d y v π')
    (rightSquare : ∀ x t y v, Rd_entry_d x t τ → Rd_entry_d x y j₁ →
      Rd_entry_d t v j₂ → Rd_entry_d y v τ')
    (triangle : It_comp_d π' τ' σ)
    (label : Rd_entry_d θ θ' j)
    (hα : M.mem α X) (hA : M.mem A X) (θA : M.mem θ A)
    (rank : Vr_d X α A) (sum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α θ ω) (slice : Smem_d (kp_pair_l (ZF.modelsKP Z)) a A Q) :
    ∃ χ ψ χ' ψ' αP αN αM AP AN AM p₀ n₀ m₀ QP QN QM f g h,
      Rd_entry_d θ χ π ∧ Rd_entry_d χ ψ τ ∧ Rd_entry_d χ χ' j₁ ∧ Rd_entry_d ψ ψ' j₂ ∧
      Rd_entry_d θ' χ' π' ∧ Rd_entry_d χ' ψ' τ' ∧ Rd_entry_d θ' ψ' σ ∧
      M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) αP θ' ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) αN χ' ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) αM ψ' ω ∧
      M.mem AP P ∧ M.mem AN N ∧ M.mem AM M₂ ∧ M.mem θ' AP ∧ M.mem χ' AN ∧ M.mem ψ' AM ∧
      Vr_d P αP AP ∧ Vr_d N αN AN ∧ Vr_d M₂ αM AM ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) p₀ AP QP ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) n₀ AN QN ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) m₀ AM QM ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) f π' AP ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) g τ' AN ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) h σ AP ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p₀ n₀ AP AN f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω n₀ m₀ AN AM g ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p₀ m₀ AP AM h ∧
      It_comp_d f g h ∧
      ∃ AY AV aY aV QY QV π₀ τ₀ i₀ i₁ i₂ d₁ d₂,
        Smem_d (kp_pair_l (ZF.modelsKP Z)) aY AY QY ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) aV AV QV ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) π₀ π A ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) τ₀ τ AY ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) i₀ j A ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) i₁ j₁ AY ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) i₂ j₂ AV ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a aY A AY π₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω aY aV AY AV τ₀ ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a p₀ A AP i₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω aY n₀ AY AN i₁ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω aV m₀ AV AM i₂ ∧
        It_comp_d i₀ f d₁ ∧ It_comp_d π₀ i₁ d₁ ∧ It_comp_d i₁ g d₂ ∧ It_comp_d τ₀ i₂ d₂ := by
  have srcX := it_source_mem_l Z modelX source
  obtain_dep ⟨_, srcY⟩ := srcX.image_mem_l Z modelX.1 modelY transY topLeft
  obtain_dep ⟨_, srcV⟩ := (it_source_mem_l Z modelY srcY).image_mem_l Z modelY.1 modelV transV topRight
  obtain_dep ⟨_, srcP⟩ := srcX.image_mem_l Z modelX.1 modelP transP downLeft
  obtain_dep ⟨_, srcN⟩ := (it_source_mem_l Z modelY srcY).image_mem_l Z modelY.1 modelN transN downMiddle
  obtain_dep ⟨_, srcM₂⟩ := (it_source_mem_l Z modelV srcV).image_mem_l Z modelV.1 modelM₂ transM₂ downRight
  obtain_dep ⟨θ₀, αP, AP, p₀, QP, i₀, θθ₀, _, AAP, sumP, _, hAP, θ₀AP, rankP, cutP, di₀, mi₀⟩ :=
    it_intermediary_rank_image_l Z source srcP modelX modelP downLeft hα hA θA rank sum slice
  have eq := downLeft.1.1.1.2 θ θ₀ θ' θθ₀ label
  subst θ₀
  obtain_dep ⟨χ, αY, AY, aY, QY, π₀, θχ, _, AAY, sumY, hαY, hAY, χAY, rankY, cutY, tp, mp⟩ :=
    it_intermediary_rank_image_l Z source srcY modelX modelY topLeft hα hA θA rank sum slice
  obtain_dep ⟨χ', αN, AN, n₀, QN, i₁, χχ', _, AYAN, sumN, _, hAN, χ'AN, rankN, cutN, di₁, mi₁⟩ :=
    it_intermediary_rank_image_l Z srcY srcN modelY modelN downMiddle hαY hAY χAY rankY sumY cutY
  obtain_dep ⟨ψ, αV, AV, aV, QV, τ₀, χψ, _, AYAV, sumV, hαV, hAV, ψAV, rankV, cutV, tt, mt⟩ :=
    it_intermediary_rank_image_l Z srcY srcV modelY modelV topRight hαY hAY χAY rankY sumY cutY
  obtain_dep ⟨ψ', αM, AM, m₀, QM, i₂, ψψ', _, AVAM, sumM, _, hAM, ψ'AM, rankM, cutM, di₂, mi₂⟩ :=
    it_intermediary_rank_image_l Z srcV srcM₂ modelV modelM₂ downRight hαV hAV ψAV rankV sumV cutV
  obtain_dep ⟨f, d₁, _, rf, mf, d₁a, d₁b⟩ :=
    it_intermediary_rank_square_l Z srcP srcN modelP modelN bottomLeft cutP cutN
      mp mi₀ mi₁ tp di₀ di₁ leftSquare AAY AAP AYAN
  obtain_dep ⟨g, d₂, _, rg, mg, d₂a, d₂b⟩ :=
    it_intermediary_rank_square_l Z srcN srcM₂ modelN modelM₂ bottomRight cutN cutM
      mt mi₁ mi₂ tt di₁ di₂ rightSquare AYAV AYAN AVAM
  obtain_dep ⟨h, rh, mh, cmp⟩ := it_intermediary_rank_comp_l Z mf mg rf rg triangle
  have img₁ := leftSquare θ χ θ' χ' θχ label χχ'
  have img₂ := rightSquare χ ψ χ' ψ' χψ χχ' ψψ'
  exact ⟨χ, ψ, χ', ψ', αP, αN, αM, AP, AN, AM, p₀, n₀, m₀, QP, QN, QM, f, g, h,
    θχ, χψ, χχ', ψψ', img₁, img₂, (triangle.2 θ' ψ').mpr ⟨χ', img₁, img₂⟩, sumP, sumN, sumM,
    hAP, hAN, hAM, θ₀AP, χ'AN, ψ'AM, rankP, rankN, rankM, cutP, cutN, cutM,
    rf, rg, rh, mf, mg, mh, cmp, AY, AV, aY, aV, QY, QV, π₀, τ₀, i₀, i₁, i₂, d₁, d₂,
    cutY, cutV, tp, tt, di₀, di₁, di₂, mp, mt, mi₀, mi₁, mi₂, d₁a, d₁b, d₂a, d₂b⟩

end YesMetaZFC.SetTheory.LargeCardinal
