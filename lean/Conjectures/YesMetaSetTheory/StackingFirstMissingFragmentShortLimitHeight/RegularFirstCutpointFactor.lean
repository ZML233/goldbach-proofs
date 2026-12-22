import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularCollapseFirstMissing
import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularSelectedCutpointFactor
import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.ShortLimitLayer
import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.ShortOrdinalHeight

/-! # 同一个原坍塌的最早片段与实际短因子

对原逆坍塌构造全长图及其最早缺失片段。在真切点分支，用同一
源栈和限制图实现短超幂。短主图的受测部分保留选中片段的缺失性
及较早片段的目标内见证。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

include C in
/-- 当原栈与目标在源载体上读取相同序列谓词时，原栈属于目标。
    原栈的实际序数高度在目标中给出分离两层的见证。 -/
private theoremₛ stacking_regular_source_layer_in_target_l
    {A B E E₀ a b lam : M.Domain}
    (oa : M.IsOrdinal a) (levA : Ja_value_d E a A)
    (ob : M.IsOrdinal b) (levB : Ja_value_d E₀ b B)
    (olam : M.IsOrdinal lam) (height : Ra_height_d lam A) (lamB : M.mem lam B)
    (agree : ∀ x, M.mem x A → (M.mem x E ↔ M.mem x E₀)) : M.mem A B := by
  let L := ZF.models_kpi_l (ZFC.models_zf_l C)
  have samePredicate := ja_value_congr_l L oa levA agree
  have outside : ¬ M.mem lam A := fun inside =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) lam ((height lam).mpr ⟨inside, olam⟩)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) oa ob with eq | below | above
  · have same := ja_value_unique_l L (eq ▸ samePredicate) levB
    exact (outside (same.symm ▸ lamB)).elim
  · exact ja_value_mem_l L below samePredicate levB
  · have bA := ja_value_mem_l L above levB samePredicate
    exact (outside (ja_value_trans_l L samePredicate B bA lam lamB)).elim

/-- 真切点处分解原图，并认证同一个最早缺失片段。若源是极限 Jensen 层，
同一短主图在原代表诱导的谓词语言中为 Σ₁ 初等，且其序数像的上确界是短载体的高度。 -/
theoremₛ stacking_regular_first_cutpoint_factor_l
    {ω θ P T k κ γ lam A E B E' p t R S F D U E₀ a b : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ) (κlim : M.IsLimitOrdinal κ)
    (lim : M.IsLimitOrdinal θ) (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (trP : M.TransitiveSet P) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k) (κγ : Rd_entry_d κ γ k)
    (fixed : ∀ ν, M.mem ν κ → Rd_entry_d ν ν k)
    (stackEdge : Rd_entry_d A B k) (eEdge : Rd_entry_d E E' k)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem E' Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P)
    (largeTarget : ∃ W μ, M.IsPowerSetOf W γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (cert : Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam A E F)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x z, Rd_entry_d x z F ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y k ∧ ∀ s, M.mem s z ↔ M.mem s y ∧ M.mem s lam)
    (oa : M.IsOrdinal a) (levA : Ja_value_d E a A) (heightA : Ra_height_d lam A)
    (ob : M.IsOrdinal b) (levB : Ja_value_d E₀ b B)
    (agree : ∀ x, M.mem x A → (M.mem x E ↔ M.mem x E₀)) :
    ∃ Full W j α H, M.IsPowerSetOf W γ ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Full D W ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Full k D ∧ Je_fragment_d lam Full F ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ γ A E Full ∧
      Stacking_stack_map_d (ZF.modelsKP (ZFC.models_zf_l C)) κ γ A B j ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) j k A ∧ M.IsOrdinal α ∧ M.mem κ α ∧
      Je_fragment_d α Full H ∧ Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ α A E H ∧
      (∀ ξ, M.mem ξ α → Je_cutpoint_d A κ γ j ξ → ∃ D', M.mem D' B ∧ Je_fragment_d ξ H D') ∧
      ((α = γ ∧ H = Full) ∨ Je_cutpoint_d A κ γ j α ∧ ¬ M.mem H B ∧
        ∃ G V' L q e, Dj_real_d (ZF.modelsKP (ZFC.models_zf_l C)) κ A γ α B j A G V' L ∧ Dj_principal_d κ α A G V' L q ∧
          M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) q A V' ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e V' B ∧ It_comp_d q e j ∧
          (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
            (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) q) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
          (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
            (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) e) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
          Rd_entry_d κ α q ∧ (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ q) ∧
          Rd_entry_d α γ e ∧ (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ e) ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H q D ∧
          (∀ {c₀ R₀}, M.IsLimitOrdinal a → (srcA : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₀ A E R₀) →
            ∃ Eₛ d₀ S₀ bₛ θₛ h, ∃ dstV : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₀ V' Eₛ S₀,
              Dj_ext_predicate_d α G V' L j E Eₛ ∧ M.IsLimitOrdinal bₛ ∧ Ja_value_d Eₛ bₛ V' ∧
              Ra_cofinal_d V' q ∧ Spred_s1map_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₀ R₀ d₀ S₀ q srcA.1 dstV.1 ∧
              Ra_height_d θₛ V' ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) h q lam ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) h lam θₛ ∧
              ∀ y, M.mem y V' → ∃ i l U W, M.mem i a ∧ M.mem l bₛ ∧ Ja_value_d E i U ∧
                Ja_value_d Eₛ l W ∧ Rd_entry_d i l q ∧ Rd_entry_d U W q ∧ M.mem y W)) := by
  have trA := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) levA
  have trT := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT
  have κA := ((domain κ).mp (graph.input_mem_of_pairMember cert.2.2.2.2.2.1)).1
  have oγ := cert.2.1.isCardinal.1
  have γB := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst κγ stackEdge).mp κA
  have κB := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) levB γ γB κ cert.2.2.2.2.1
  have sourceInB : M.mem A B := by
    rcases cert.1 with same | shorter
    · exact stacking_regular_source_layer_in_target_l C oa levA ob levB (same.symm ▸ oγ)
        heightA (same.symm ▸ γB) agree
    · exact stacking_regular_source_layer_in_target_l C oa levA ob levB (oγ.mem shorter)
        heightA (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) levB γ γB lam shorter) agree
  obtain_dep ⟨Full, W, j, α, H, power, full, fullRestrict, originalFragment, fullCert,
    stackRestrict, _, _, fixedJ, oα, above, selected, split, shortCert, fullRows, _, earlier⟩ :=
    stacking_regular_first_missing_collapse_fragment_l C wf hw wκ lim γθ hT trP src dst map κγ fixed
      stackEdge trA eEdge smallE closed largeTarget cert graph domain rows ob levB κB (.inr sourceInB)
  have stackMap := stacking_stack_map_of_restriction_l (ZFC.models_zf_l C) hw trP trT src dst map κγ stackEdge κA stackRestrict
  refine ⟨Full, W, j, α, H, power, full, fullRestrict, originalFragment, fullCert, stackMap,
    stackRestrict, oα, above, selected, shortCert, earlier, ?_⟩
  rcases split with atFull | ⟨cut, missing⟩
  · exact .inl atFull
  · obtain_dep ⟨G, V', L, q, e, real, main, qInj, eInj, factor, qDelta, eDelta, qMove,
      qFixed, eMove, eFixed, measured, _, pool, choice⟩ := stacking_regular_realize_selected_cutpoint_l (ZFC.models_zf_l C)
        stackMap hw κlim oa levA cut above fixedJ fullCert full domain fullRows selected
    refine .inr ⟨cut, missing, G, V', L, q, e, real, main, qInj, eInj, factor,
      qDelta, eDelta, qMove, qFixed, eMove, eFixed, measured, ?_⟩
    intro c₀ R₀ limA srcA
    obtain_dep ⟨Eₛ, d₀, S₀, bₛ, dstV, marked, limV, levV, cof, sigma, prefixes⟩ :=
      stacking_short_limit_layer_l (ZFC.models_zf_l C) limA levA pool choice real main srcA
    obtain_dep ⟨θₛ, h, heightV, restriction, sequence⟩ := stacking_cofinal_ordinal_restriction_l (ZFC.models_zf_l C)
      limA levA heightA (real.trans_l (ZFC.models_zf_l C)) srcA dstV sigma.s0_l cof
    exact ⟨Eₛ, d₀, S₀, bₛ, θₛ, h, dstV, marked, limV, levV, cof, sigma, heightV, restriction, sequence, prefixes⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
