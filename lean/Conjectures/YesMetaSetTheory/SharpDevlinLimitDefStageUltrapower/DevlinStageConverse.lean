import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageRestriction
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageZeroType
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeHigher
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinCanonicalUncollapse

/-! # 由原跨层嵌入得到 Devlin V.4.2 的实际公式实数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- V.4.2 由原商坍塌在类型 ω₁ 层上的实际自嵌入构造公式实数。
    两种原源共用类型层、限制图、不可分辨元枚举和实数的构造。 -/
theoremₛ sharp_devlin_power_converse_l
    {ω γ : M.Domain} (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (og : M.IsOrdinal γ) (measure : M.Domain → M.Domain → Prop)
    (motion : ∀ ⦃height X : M.Domain⦄,
      J_d height X → M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) height → M.mem ω height → M.mem γ X →
      ∃ P U c R G d q Q T a Y f b S π γ₁,
        measure P U ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧ Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q Q T ∧
        Wf_rel_d Q T ∧ Wc_iso_d Q T Y f ∧ J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
        (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
          ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) ∧
        (∀ v, M.mem v γ → Rd_entry_d v v π) ∧ Rd_entry_d γ γ₁ π ∧ M.mem γ γ₁ ∧
        ∀ η, M.mem η X → Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ η → Rd_entry_d η η π) :
    ∃ θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁,
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω ∧ Sharp_gamma_type_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ θ κ ∧ M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Λ κ ∧
      Jh_value_d κ C ∧ Jh_value_d Λ X ∧ measure P U ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧ Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q Q T ∧ Wf_rel_d Q T ∧ Wc_iso_d Q T Y f ∧
      J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
      (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) ∧
      Rd_entry_d C C π ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) r C C ∧
      (∀ x y, Rd_entry_d x y r ↔ M.mem x C ∧ Rd_entry_d x y π) ∧
      ∃ hn : Nonempty {x // M.mem x C}, ∃ δ : (rt_model_l C hn).Domain,
        ∃ e : (rt_model_l C hn).Domain → (rt_model_l C hn).Domain,
          δ.val = γ ∧ Pe_d e ∧ (∀ x, Rd_entry_d x.val (e x).val r) ∧
          (e δ).val = γ₁ ∧ M.mem γ γ₁ ∧
          (∀ x : (rt_model_l C hn).Domain, M.mem x.val γ → e x = x) ∧
          (∀ x : (rt_model_l C hn).Domain, M.mem x.val κ → Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ x.val → e x = x) ∧
          ∃ c₀ R₀ z E H D, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ C R₀ ∧ M.mem z C ∧ (∀ x, ¬ M.mem x z) ∧
            M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ ∧
            ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H ω ∧ M.MemberSubset H C ∧
            Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C z z H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω C R₀ H D ∧
            SharpTailMoves_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H) := by
  obtain_dep ⟨θ, κ, _, _, _, _, _, first, _, wκ, γκ, typed, _, _, _, _, _, _, _, Λ, succ, reg, _⟩ :=
    sharp_gamma_omegaOne_frame_above_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC (b := γ) hw og og
  have zero := sharp_gamma_type_zero_of_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) typed
  have card := zero.1.1
  have κΛ := succ.2.1
  have wΛ := reg.isCardinal.1.transitive κ κΛ ω wκ
  obtain ⟨C, layer⟩ := jh_value_exists_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) κ
  obtain ⟨X, stage⟩ := jh_value_exists_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) Λ
  have cut := jh_uncountable_cardinal_height_l ZC hw card wκ layer
  have γC : M.mem γ C := ((cut γ).mp γκ).1
  have CX := jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) κΛ layer stage
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage
  have trC := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer
  have γX := trX C CX γ γC
  have κX : M.mem κ X := ((jh_uncountable_cardinal_height_l ZC hw reg.isCardinal wΛ stage κ).mp κΛ).1
  obtain_dep ⟨P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, γ₁,
    measureProof, src, power, wf, iso, layerY, dst, map, original, lower, γγ₁, moved, fixZero⟩ :=
    motion ⟨reg.isCardinal.1, stage⟩ reg wΛ γX
  have CC := sharp_devlin_stage_layer_fixed_l ZC hw reg.isCardinal wΛ κΛ layer stage
    src dst iso.transitive map (fixZero κ κX zero)
  let hn : Nonempty {x // M.mem x C} := ⟨⟨γ, γC⟩⟩
  let N := rt_model_l C hn
  let δ : N.Domain := ⟨γ, γC⟩
  obtain_dep ⟨r, fn, read, e, pe, eread⟩ := sharp_devlin_stage_self_restriction_l ZC
    hw trX iso.transitive src dst map trC CC hn
  have readOriginal (x : N.Domain) : Rd_entry_d x.val (e x).val π := ((read _ _).mp (eread x)).2
  have image : (e δ).val = γ₁ := map.1.1.1.2 γ (e δ).val γ₁ (readOriginal δ) γγ₁
  have movedE : M.mem δ.val (e δ).val := image.symm ▸ moved
  have fixedE (x : N.Domain) (edge : Rd_entry_d x.val x.val π) : e x = x :=
    Subtype.ext (map.1.1.1.2 x.val (e x).val x.val (readOriginal x) edge)
  have fixedLower (x : N.Domain) (less : M.mem x.val γ) : e x = x := fixedE x (lower x.val less)
  have fixedZero (x : N.Domain) (_ : M.mem x.val κ) (ht : Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ x.val) : e x = x :=
    fixedE x (fixZero x.val (trX C CX x.val x.property) ht)
  have ωω : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw, ωω⟩
  have limθ := (ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw infinite first).isLimitOrdinal
  obtain_dep ⟨τ, χ, U₀, F, W, _, _, oχ, root, history, top, point⟩ :=
    sharp_gamma_type_frame_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) typed
  obtain_dep ⟨c₀, R₀, _, _, z, E, H, D, model, _, inside, _, _, _, zC, empty,
      bij, inc, _, _, _, _, ind, real, _, _, moves⟩ :=
    sharp_devlin_canonical_uncollapse_l ZC hw standard layer δ og e pe movedE
      fixedLower fixedZero history oχ root top point limθ
  have uncountable : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H ω := by
    rintro ⟨f₀, hf₀⟩
    exact first.not_cardinalLessOrEqual (ZF.modelsKP (ZFC.models_zf_l ZC)) (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) bij.1 hf₀)
  exact ⟨θ, κ, Λ, C, X, P, U, c, R, G, d, q, Q, T, a, Y, f, b, S, π, r, γ₁,
    first, typed, succ, layer, stage, measureProof, src, power, wf, iso, layerY, dst, map, original,
    CC, fn, read, hn, δ, e, rfl, pe, eread, image, moved, fixedLower, fixedZero,
    c₀, R₀, z, E, H, D, model, zC, empty, bij, inc, uncountable, inside, ind, real, moves⟩

/-- V.4.3 的原测度、函数商和坍塌图给出同一个 `Jκ` 上的自嵌入。
    V.4.2 从它构造 ω₁ 长的不可分辨元及其纯公式实数，并给出同一坐标上的逐点移动。 -/
theoremₛ sharp_devlin_stage_converse_l
    {ω ν α A B cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν) (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (source : J_d α A) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j) :
    ∃ θ κ Λ C X P U c R G d q Q T a Y f b S π r γ₁,
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω ∧ Sharp_gamma_type_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ θ κ ∧ M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Λ κ ∧
      Jh_value_d κ C ∧ Jh_value_d Λ X ∧ DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧ Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q Q T ∧ Wf_rel_d Q T ∧ Wc_iso_d Q T Y f ∧
      J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
      (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) ∧
      Rd_entry_d C C π ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) r C C ∧
      (∀ x y, Rd_entry_d x y r ↔ M.mem x C ∧ Rd_entry_d x y π) ∧
      ∃ hn : Nonempty {x // M.mem x C}, ∃ δ : (rt_model_l C hn).Domain,
        ∃ e : (rt_model_l C hn).Domain → (rt_model_l C hn).Domain,
          δ.val = γ ∧ Pe_d e ∧ (∀ x, Rd_entry_d x.val (e x).val r) ∧
          (e δ).val = γ₁ ∧ M.mem γ γ₁ ∧
          (∀ x : (rt_model_l C hn).Domain, M.mem x.val γ → e x = x) ∧
          (∀ x : (rt_model_l C hn).Domain, M.mem x.val κ → Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ x.val → e x = x) ∧
          ∃ c₀ R₀ z E H D, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ C R₀ ∧ M.mem z C ∧ (∀ x, ¬ M.mem x z) ∧
            M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ ∧
            ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H ω ∧ M.MemberSubset H C ∧
            Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ C z z H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω C R₀ H D ∧
            SharpTailMoves_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H) := by
  apply sharp_devlin_power_converse_l ZC hw standard og
    (DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ')
  intro height X stage reg wHeight γX
  exact sharp_devlin_stage_original_motion_l ZC hw inf og small source thin trB srcA srcB elem row seed
    fixed stage reg wHeight γX

end YesMetaZFC.SetTheory.InnerModel
