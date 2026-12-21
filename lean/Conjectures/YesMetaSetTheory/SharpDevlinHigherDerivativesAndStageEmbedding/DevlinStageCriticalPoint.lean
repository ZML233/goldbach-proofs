import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinStageSmallFiber
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinStageUltrapowerCollapse

/-! # Devlin V.4.7(i–ii) 的原常值图临界点 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 原投影的两个类坍塌后的实际成员关系，由原代表上的大集方程读取。 -/
theoremₛ sharp_devlin_stage_rep_member_l {γ X U R c G q C T Y f g h t s a b : M.Domain}
    (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R c G q C T) (iso : Wc_iso_d C T Y f)
    (gt : Rd_entry_d g t q) (hs : Rd_entry_d h s q)
    (ta : Rd_entry_d t a f) (sb : Rd_entry_d s b f) :
    M.mem a b ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) X U R g h :=
  (iso.member t (iso.function.bound_l ta).1 s (iso.function.bound_l sb).1
    a (iso.function.bound_l ta).2 b (iso.function.bound_l sb).2 ta sb).symm.trans
    (power.relation g h t s gt hs)

private theoremₛ devlin_stage_fiber_preimage_l
    {ω ν α A B j γ γ' P U c X R G d q C T Y f b π v y : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν) (oγ : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (measure : DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U)
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j)
    (trX : M.TransitiveSet X) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R)
    (family : ∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g)
    (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T) (iso : Wc_iso_d C T Y f)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π)
    (graph : ∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
      ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f)
    (vγ : M.mem v γ) (vy : Rd_entry_d v y π) :
    ∀ a, M.mem a y → ∃ x, M.mem x v ∧ Rd_entry_d x a π := by
  intro a ay
  obtain_dep ⟨vX, h, s, hG, constant, hs, sy⟩ := (graph v y).mp vy
  obtain_dep ⟨t, tC, ta⟩ := iso.onto a (iso.transitive y (iso.function.bound_l sy).2 a ay)
  obtain_dep ⟨g, gt⟩ := (power.map.range t).mp tC
  have gG := power.map.projection.input_mem_of_pairMember gt
  have hf := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (power.map.functions h hG)
  obtain_dep ⟨V, VU, point⟩ :=
    (sharp_devlin_stage_rep_member_l ZC power iso gt hs ta sy).mp ay
  have values i (hi : M.mem i V) : ∃ x, M.mem x v ∧ Rd_entry_d i x g := by
    obtain_dep ⟨x, _, z, _, ix, iz, xz⟩ := point i hi
    have iz' := constant i (measure.ultra.base.bounds V VU i hi)
    have eq := hf.1.2 i z v iz iz'
    exact ⟨x, eq ▸ ((src.2 x z).mp xz).2.2, ix⟩
  obtain_dep ⟨x, H, xv, HU, sameValue⟩ :=
    sharp_devlin_stage_small_fiber_l ZC hw inf thin oγ small measure fixed vγ ((family g).mp gG).1 VU values
  have xX := trX v vX x xv
  obtain_dep ⟨z, zY, xz⟩ := map.1.1.2.2 x xX
  obtain_dep ⟨_, h', s', _, witness, hs', sz⟩ := (graph x z).mp xz
  have meet : Rp_eq_d X U g h' :=
    ⟨H, HU, fun i hi => ⟨x, xX, sameValue i hi, witness i (measure.ultra.base.bounds H HU i hi)⟩⟩
  have eq := (rp_kernel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 measure.ultra.base power.map gt hs').mpr meet
  have az := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) iso.function).1.2 t a z ta (eq.symm ▸ sz)
  exact ⟨x, xv, az.symm ▸ xz⟩

/-- 每个低序数的坍塌像恰有较低常值像为成员。内部成员归纳读回原对角线。 -/
theoremₛ sharp_devlin_stage_fixed_below_l
    {ω ν α A B j γ γ' P U c X R G d q C T Y f b S π : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν) (oγ : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (measure : DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U)
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j)
    (γX : M.mem γ X) (trX : M.TransitiveSet X) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R)
    (family : ∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g)
    (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T) (iso : Wc_iso_d C T Y f)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π)
    (graph : ∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
      ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) :
    ∀ v, M.mem v γ → Rd_entry_d v v π := by
  let φ : UnarySchema 2 := ⟨closedₛ .imp (.mem .newest (.bound 2))
    (rd_entry0_m .newest .newest (.bound 1))⟩
  let ρ : Env M 2 := ⟨Fin.cases π (fun _ => γ), fun _ => γ⟩
  have read v : φ.denote ρ v ↔ M.mem v γ → Rd_entry_d v v π := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l (ZFC.models_zf_l ZC).1] <;> rfl
  intro v
  apply (read v).mp (ZF.mem_ind_l M (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) φ ρ ?_ v)
  intro a ih
  apply (read a).mpr
  intro aγ
  have aX := trX γ γX a aγ
  obtain_dep ⟨y, _, ay⟩ := map.1.1.2.2 a aX
  have previous := devlin_stage_fiber_preimage_l ZC hw inf thin oγ small measure fixed trX src
    family power iso map graph aγ ay
  have lower x (xa : M.mem x a) : Rd_entry_d x x π :=
    (read x).mp (ih x xa) (oγ.transitive a aγ x xa)
  have eq : y = a := by
    apply (ZFC.models_zf_l ZC).1.eq_of_same_members
    intro x
    constructor
    · intro xy
      obtain ⟨u, ua, ux⟩ := previous x xy
      exact (map.1.1.1.2 u u x (lower u ua) ux) ▸ ua
    · intro xa
      exact (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw src dst (lower x xa) ay).mp xa
  exact eq ▸ ay

private theoremₛ devlin_stage_tail_l {ω α A B j γ γ' P U x : M.Domain}
    (hw : M.IsOmega ω) (oγ : M.IsOrdinal γ)
    (measure : DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U)
    (xγ : M.mem x γ) (fixed : Rd_entry_d x x j) :
    ∃ H, M.mem H U ∧ ∀ i, M.mem i H → M.mem i γ ∧ M.mem x i := by
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .mem (.bound 1) .newest
    delta0 := deltaₛ .mem .. }
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have read i : φ.toUnarySchema.denote ρ i ↔ M.mem x i := by
    simp only [φ, schema_eval, Formula.satisfies_mem_iff] <;> rfl
  obtain_dep ⟨H, cH, cut⟩ := l_separation_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) φ ρ (fun _ => l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (oγ.mem xγ))
    (l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) oγ)
  have spec i : M.mem i H ↔ M.mem i γ ∧ M.mem x i :=
    (cut i).trans (and_congr_right fun _ => read i)
  obtain ⟨_, _, elem⟩ := measure.embedding
  have hit := ed_value_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw elem (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) measure.source.2)
    measure.targetTransitive measure.criticalRow measure.seed measure.trace φ ρ ρ (fun _ => fixed)
    (measure.covers H cH (fun i hi => ((spec i).mp hi).1)) cut
  exact ⟨H, hit.mpr ((read γ).mpr xγ), fun i hi => (spec i).mp hi⟩

/-- 恒等代表在原商中的坍塌像位于 π(γ) 下方，并包含 γ 的全部成员。 -/
theoremₛ sharp_devlin_stage_critical_move_l
    {ω α A B j γ γ' P U c X R G d q C T Y f b S π y : M.Domain}
    (hw : M.IsOmega ω) (oγ : M.IsOrdinal γ)
    (measure : DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U)
    (fixed : ∀ x, M.mem x γ → Rd_entry_d x x j)
    (trX : M.TransitiveSet X) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R)
    (family : ∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g)
    (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T) (iso : Wc_iso_d C T Y f)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π)
    (graph : ∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
      ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f)
    (lower : ∀ v, M.mem v γ → Rd_entry_d v v π) (γy : Rd_entry_d γ y π) :
    M.mem γ y := by
  obtain_dep ⟨γX, h, s, _, constant, hs, sy⟩ := (graph γ y).mp γy
  obtain_dep ⟨g, cg, fn, diag⟩ := sharp_devlin_stage_identity_l ZC oγ
  have gG := (family g).mpr ⟨cg, fn.mono_target_l (trX γ γX)⟩
  obtain_dep ⟨t, tC, gt⟩ := power.map.projection.2.2 g gG
  obtain_dep ⟨a, _, ta⟩ := iso.function.2.1 t tC
  have ay : M.mem a y := (sharp_devlin_stage_rep_member_l ZC power iso gt hs ta sy).mpr
    ⟨γ, measure.ultra.base.top, fun v hv => ⟨v, trX γ γX v hv, γ, γX, diag v hv,
      constant v hv, (src.2 v γ).mpr ⟨trX γ γX v hv, γX, hv⟩⟩⟩
  have sub : M.MemberSubset γ a := by
    intro v hv
    obtain_dep ⟨vX, h', s', _, hv', hs', sv⟩ := (graph v v).mp (lower v hv)
    obtain_dep ⟨H, HU, tail⟩ := devlin_stage_tail_l ZC hw oγ measure hv (fixed v hv)
    exact (sharp_devlin_stage_rep_member_l ZC power iso hs' gt sv ta).mpr
      ⟨H, HU, fun i hi => ⟨v, vX, i, trX γ γX i (tail i hi).1,
        hv' i (tail i hi).1, diag i (tail i hi).1,
        (src.2 v i).mpr ⟨vX, trX γ γX i (tail i hi).1, (tail i hi).2⟩⟩⟩
  exact ordinal_down_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oγ (map.ordinal_l (ZFC.models_zf_l ZC) hw trX iso.transitive src dst γy oγ) sub ay

end YesMetaZFC.SetTheory.InnerModel
