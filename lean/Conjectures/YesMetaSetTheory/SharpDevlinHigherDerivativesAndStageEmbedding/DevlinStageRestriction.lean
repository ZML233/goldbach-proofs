import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinStageConstructibility
import YesMetaZFC.Model.SetTheory.Embedding.Relative

/-! # Devlin V.4.3 的原坍塌图固定并限制到真实 Jensen 层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ devlin_stage_jensen_row_l (hE : Extensional M) (ρ : Env M 3) :
    Formula.satisfies ρ ((rc_value_s jh_op_s).matrix_m Fin.elim0 (.bound 2) (.bound 1) .newest) ↔
      ∃ A F, Rc_cert_d jh_op_s (jh_env_l (ρ.free 0)) A F (ρ.bound 0) ∧
        M.mem (ρ.bound 2) A ∧ Rd_entry_d (ρ.bound 2) (ρ.bound 1) F := by
  let e : Fin 0 → Term 3 := Fin.elim0
  have env : (⟨fun i => (e i).eval ρ, fun _ => ρ.free 0⟩ : Env M 0) = jh_env_l (ρ.free 0) := by
    rw [jh_env_l, Env.mk.injEq]
    exact ⟨funext (fun i => Fin.elim0 i), rfl⟩
  rw [← env]
  exact rc_matrix_anchor_sat_l hE jh_op_s ρ e (.bound 2) (.bound 1) .newest (.free 0)

/-- 正则源层内的真实构造证书包含 `κ` 行。用原嵌入传输此行的有界矩阵，
    再由 Jensen 值唯一性识别 `Jκ` 的像。 -/
theoremₛ sharp_devlin_stage_layer_fixed_l {ω κ Λ C X c R b Y S π : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Λ) (wΛ : M.mem ω Λ)
    (κΛ : M.mem κ Λ) (layer : Jh_value_d κ C) (stage : Jh_value_d Λ X)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S) (trY : M.TransitiveSet Y)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π) (fixed : Rd_entry_d κ κ π) : Rd_entry_d C C π := by
  have CX := jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) κΛ layer stage
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage
  let nx : Nonempty {x // M.mem x X} := ⟨⟨C, CX⟩⟩
  let N := rt_model_l X nx
  let point : N.Domain := ⟨C, CX⟩
  let ρ : Env N 0 := ⟨Fin.elim0, fun _ => point⟩
  have native : Formula.satisfies ρ (.forallE (l_m .newest)) :=
    (Structure.satisfiesSentence_iff N Axioms.vl_axiom).mp
      (sharp_devlin_stage_vl_l ZC hw card wΛ stage nx) ρ.free
  have witness := (Formula.satisfies_forall_iff ρ (l_m .newest)).mp native point
  obtain ⟨T, hT⟩ := (Formula.satisfies_exists_iff (ρ.push point) (l0_m .newest (.bound 1))).mp witness
  let τ : Env M 2 := image_env_l (M := N) (N := M) Subtype.val ((ρ.push point).push T)
  have cert : L0_d T.val C := (l0_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)) τ .newest (.bound 1)).mp
    ((rt_model_delta_l trX nx (l0_delta_l .newest (.bound 1)) ((ρ.push point).push T)).mp hT)
  obtain_dep ⟨a, W, _, _, oa, CW, A, F, hist, aA, aW⟩ := cert
  have hW : Jh_value_d a W :=
    (rc_value_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)).1 jh_op_s (jh_env_l a) a W).mpr ⟨T.val, A, F, hist, aA, aW⟩
  have κa : M.mem κ a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (card.1.mem κΛ) oa with eq | lt | gt
    · subst a
      have same := jh_value_unique_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hW layer
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) C (same ▸ CW)).elim
    · exact lt
    · have WC := jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) gt hW layer
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) C (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer W WC C CW)).elim
  have κA := hist.hereditary a aA κ κa
  obtain_dep ⟨V, _, κV⟩ := hist.function.2.1 κ κA
  have hV : Jh_value_d κ V := by
    change (rc_value_s jh_op_s).schema.denote (jh_env_l κ) κ V
    exact (rc_value_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)).1 jh_op_s (jh_env_l a) κ V).mpr ⟨T.val, A, F, hist, κA, κV⟩
  have κC : Rd_entry_d κ C F := (jh_value_unique_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hV layer) ▸ κV
  obtain_dep ⟨D, _, CD⟩ := map.1.1.2.2 C CX
  obtain_dep ⟨U, _, TU⟩ := map.1.1.2.2 T.val T.property
  let φ : Formula 1 3 := (rc_value_s jh_op_s).matrix_m Fin.elim0 (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed :=
    S1_binary.matrix_closed_l _ _ _ _ _ (fun i => Fin.elim0 i) rfl rfl rfl
  have bounded : φ.IsDelta0 := (rc_value_s jh_op_s).matrix.delta0.bind_l _
  let ξ : Env M 3 := ⟨Fin.cases T.val (Fin.cases C (fun _ => κ)), fun _ => a⟩
  let η : Env M 3 := ⟨Fin.cases U (Fin.cases D (fun _ => κ)), fun _ => κ⟩
  have row : Formula.satisfies ξ φ :=
    (devlin_stage_jensen_row_l (ZF.modelsKP (ZFC.models_zf_l ZC)).1 ξ).mpr ⟨A, F, hist, κA, κC⟩
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw trX trY src dst map φ closed bounded ξ η
    (Fin.cases TU (Fin.cases CD (fun _ => fixed)))
  obtain_dep ⟨A', F', hist', κA', κD⟩ := (devlin_stage_jensen_row_l (ZF.modelsKP (ZFC.models_zf_l ZC)).1 η).mp (move.mp row)
  have hD : Jh_value_d κ D :=
    (rc_value_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)).1 jh_op_s (jh_env_l κ) κ D).mpr ⟨U, A', F', hist', κA', κD⟩
  exact (jh_value_unique_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hD layer) ▸ CD

/-- 限制图及其原纯公式初等性同时从两边的实际传递子层取得。 -/
theoremₛ sharp_devlin_stage_self_restriction_l {ω C X c R b Y S π : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π)
    (trC : M.TransitiveSet C) (fixed : Rd_entry_d C C π) (hn : Nonempty {x // M.mem x C}) :
    ∃ r, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) r C C ∧
      (∀ x y, Rd_entry_d x y r ↔ M.mem x C ∧ Rd_entry_d x y π) ∧
      ∃ e : (rt_model_l C hn).Domain → (rt_model_l C hn).Domain,
        Pe_d e ∧ ∀ x, Rd_entry_d x.val (e x).val r := by
  obtain_dep ⟨f, left, fread⟩ := rr_layer_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) src trX (map.1.1.input_mem_of_pairMember fixed) trC
  obtain_dep ⟨g, right, gread⟩ := rr_layer_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) dst trY (map.1.1.output_mem_of_pairMember fixed) trC
  obtain_dep ⟨r, fn, read⟩ := map.layer_map_l (ZFC.models_zf_l ZC) hw src.1 dst.1 left right fixed
  have graph x y : Rd_entry_d x y r ↔ M.mem x C ∧ Rd_entry_d x y π := by
    rw [read]
    refine and_congr_right fun hx => ⟨?_, ?_⟩
    · rintro ⟨a, b, xa, ab, yb⟩
      obtain rfl := ((fread x a).mp xa).2
      obtain rfl := ((gread y b).mp yb).2
      exact ab
    · intro edge
      have hy := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw src dst edge fixed).mp hx
      exact ⟨x, y, (fread x x).mpr ⟨hx, rfl⟩, edge, (gread y y).mpr ⟨hy, rfl⟩⟩
  have values (x : (rt_model_l C hn).Domain) : ∃ y : (rt_model_l C hn).Domain, Rd_entry_d x.val y.val r := by
    obtain_dep ⟨y, hy, entry⟩ := fn.1.2.2 x.val x.property
    exact ⟨⟨y, hy⟩, entry⟩
  obtain_dep ⟨e, eread⟩ := Classical.axiomOfChoice values
  obtain_dep ⟨i, identity, iread⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (c := c) hw
  refine ⟨r, fn, graph, e, ?_, eread⟩
  intro n φ closed ρ
  exact smap_peer_l (ZFC.models_zf_l ZC) hw src.1 src.1 dst.1 identity map left right
    ((iread C C).mpr ⟨left.member, rfl⟩) fixed hn hn φ closed ρ (image_env_l e ρ)
    (fun j => (ρ.bound j).val) (fun j => (ρ.bound j).val) (fun j => (e (ρ.bound j)).val)
    (fun j => (iread _ _).mpr ⟨trX C left.member _ (ρ.bound j).property, rfl⟩)
    (fun j => ((graph _ _).mp (eread (ρ.bound j))).2)
    (fun j => (fread _ _).mpr ⟨(ρ.bound j).property, rfl⟩)
    (fun j => (gread _ _).mpr ⟨(e (ρ.bound j)).property, rfl⟩)

end YesMetaZFC.SetTheory.InnerModel
