import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassDiagonal

/-! # 同一固定支撑的全类常值与传递底部读回 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 用一个真正的共同秩层比较全类值和给定传递底部的原图值。 -/
theoremₛ nm_class_image_ground_agrees_l
    {ω κ ℓ U S G X D q f Y d J j x y z : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ)
    (lim : M.IsLimitOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S) (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S X)
    (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y J)
    (diag : ∀ a b, Rd_entry_d a b D ↔ M.mem a X ∧ a = b)
    (stage : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G D q f Y d J)
    (ground : ∀ a t b, M.mem a X → Nm_term_d (ZFC.models_zf_l C) ω ℓ G t → Nm_ground_term_d S a t →
      (Rd_entry_d a b j ↔ Nm_stage_value_d q f t b))
    (xX : M.mem x X) (xy : Nm_class_image_d C ω κ ℓ U x y) (xz : Rd_entry_d x z j) : y = z := by
  obtain_dep ⟨A, row⟩ := xy
  obtain_dep ⟨B, inside⟩ := nm_class_stage_cover_l C hw card above lim measure [A.source, X]
  have subA := B.source_transitive_l A.source (inside A.source (List.mem_cons_self ..))
  have subX := B.source_transitive_l X (inside X (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain_dep ⟨w, _, xw⟩ := B.elementary.1.1.2.2 x (subX x xX)
  have yw : y = w := A.ground_agrees_l B hw card.1 above lim.1 measure subA row xw
  have zw : z = w := nm_stage_source_ground_agrees_l C hw card.1 above lim.1 measure
    space B.space funs B.functionSpace subX xt yt B.target_transitive dst B.target_model
    diag B.equalRows stage B.stage ground B.ground xX xz xw
  exact yw.trans zw.symm

end YesMetaZFC.SetTheory.LargeCardinal
