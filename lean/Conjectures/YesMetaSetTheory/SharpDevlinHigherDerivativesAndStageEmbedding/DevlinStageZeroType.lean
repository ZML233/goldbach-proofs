import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinStageBoundedRepresentatives
import Conjectures.YesMetaSetTheory.SharpDevlinTypeZeroCardinalSequences.DevlinCardinalTypes

/-! # Devlin V.4.7(iii) 中零型基数的原图定点 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ devlin_stage_bounded_image_size_l {ω θ γ v X P U cX R d G q C T Y f y h s : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (wθ : M.mem ω θ)
    (γθ : M.mem γ θ) (vθ : M.mem v θ) (inhabited : ∃ x, M.mem x v)
    (trX : M.TransitiveSet X) (vX : M.mem v X) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cX X R)
    (allowed : ∀ a, M.mem a P ↔ L_d a ∧ M.MemberSubset a γ) (ultra : Rel_ultra_d γ P U)
    (family : ∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g)
    (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T) (iso : Wc_iso_d C T Y f)
    (hG : M.mem h G) (constant : Rs_const_d γ v h) (hs : Rd_entry_d h s q) (sy : Rd_entry_d s y f) :
    ∃ σ, M.mem σ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) y σ := by
  obtain_dep ⟨σ, H, σθ, _, sizeH, pool⟩ :=
    sharp_devlin_stage_bounded_pool_l ZC hw limit wθ γθ vθ allowed
  have reps := sharp_devlin_stage_bounded_rep_l ZC (limit.1.1.mem γθ) (limit.1.1.mem vθ)
    inhabited ultra trX vX src family power iso hG constant hs sy
  obtainₛ D, hD := ⟪g ∈ G | Fn0_d(γ, v, g) ∧ ∃ t ∈ C,
    rd_entry0_sat_l(g, t, q) ∧ ∃ a ∈ y, rd_entry0_sat_l(t, a, f)⟫
  obtainₛ e, fn, read := ⟪g ∈ D ↦ a ∈ y | a ∈ y ∧ ∃ t ∈ C,
    rd_entry0_sat_l(g, t, q) ∧ rd_entry0_sat_l(t, a, f)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  case total =>
    intro g gD
    obtain_dep ⟨_, _, t, tC, gt, a, ay, ta⟩ := (hD g).mp gD
    exact ⟨a, ay, t, tC, gt, ta⟩
  case unique =>
    intro g _ a b ha hb
    obtain_dep ⟨_, t, _, gt, ta⟩ := ha
    obtain_dep ⟨_, s', _, gs, sb⟩ := hb
    have eq := power.map.projection.1.2 g t s' gt gs
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) iso.function).1.2 t a b ta (eq.symm ▸ sb)
  have onto a (ay : M.mem a y) : ∃ g, M.mem g D ∧ Rd_entry_d g a e := by
    obtain_dep ⟨g, t, _, gv, gt, ta⟩ := reps a ay
    have tC := power.map.projection.output_mem_of_pairMember gt
    have gD := (hD g).mpr ⟨power.map.projection.input_mem_of_pairMember gt, gv, t, tC, gt, a, ay, ta⟩
    exact ⟨g, gD, (read g a).mpr ⟨gD, ay, t, tC, gt, ta⟩⟩
  have sub : M.MemberSubset D H := fun g gD =>
    let spec := (hD g).mp gD
    pool g ((family g).mp spec.1).1 spec.2.1
  obtain ⟨j, hj⟩ := ZFC.surjection_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC fn onto
  obtain ⟨i, hi⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) sub
  obtain ⟨f₀, fH⟩ := sizeH
  obtain ⟨s₀, sH⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hj hi
  exact ⟨σ, σθ, ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) sH fH⟩

/-- 零型点的常值像由有界的原常值像共尾。每个有界像的基数在零型点以下，故原图固定该点。 -/
theoremₛ sharp_devlin_stage_zero_type_fixed_l
    {ω γ X P U c R d G q C T Y f b S π θ y : M.Domain}
    (hw : M.IsOmega ω) (wγ : M.mem ω γ) (typed : Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ θ)
    (trX : M.TransitiveSet X) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R)
    (allowed : ∀ a, M.mem a P ↔ L_d a ∧ M.MemberSubset a γ) (ultra : Rel_ultra_d γ P U)
    (family : ∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g)
    (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T) (iso : Wc_iso_d C T Y f)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π)
    (graph : ∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
      ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f)
    (θy : Rd_entry_d θ y π) : Rd_entry_d θ θ π := by
  obtain ⟨limit, μ, γμ, cf⟩ := typed
  have oθ := limit.1.1
  have oγ := cf.isCardinal.1.mem γμ
  obtain ⟨_, cofinal⟩ := cf.hasCofinalSequence
  have lim := cofinal.isLimitOrdinal
  have μθ := cf.2.2 θ (lim.hasCofinalOrdinalSequence_self (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))))
  have γθ : M.mem γ θ := μθ.elim (fun eq => eq ▸ γμ) (fun lt => oθ.transitive μ lt γ γμ)
  have wθ := oθ.transitive γ γθ ω wγ
  obtain_dep ⟨θX, h, s, hG, constant, hs, sy⟩ := (graph θ y).mp θy
  have lower := map.ordinal_le_l (ZFC.models_zf_l ZC) hw trX iso.transitive src dst θy oθ
  have upper : M.MemberSubset y θ := by
    intro a ay
    obtain_dep ⟨g, t, cg, gfn, gt, ta⟩ := sharp_devlin_stage_bounded_rep_l ZC oγ oθ lim.2.1
      ultra trX θX src family power iso hG constant hs sy a ay
    have fn := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) gfn
    obtainₛ Rg, range := ⟪ranₛ(g)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) via fn
    obtain_dep ⟨w, wθ', bound⟩ := (cf.range_bounded_of_domain_mem (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γμ fn range).exists_bound
    obtain_dep ⟨v, vθ, wv⟩ := lim.2.2 w wθ'
    have gBound {i x} (ix : Rd_entry_d i x g) : M.mem x v :=
      (bound x ((range x).mpr ⟨i, ix⟩)).elim (fun eq => eq.symm ▸ wv)
        (fun lt => (oθ.mem vθ).transitive w wv x lt)
    obtain ⟨i, iγ⟩ := ultra.proper γ ultra.base.top
    obtain_dep ⟨u, uθ, iu⟩ := fn.2.2 i iγ
    have vX := trX θ θX v vθ
    obtain_dep ⟨z, _, vz⟩ := map.1.1.2.2 v vX
    obtain_dep ⟨_, j, r, jG, jc, jr, rz⟩ := (graph v z).mp vz
    have az := (sharp_devlin_stage_rep_member_l ZC power iso gt jr ta rz).mpr
      ⟨γ, ultra.base.top, fun i hi => by
        obtain_dep ⟨x, xθ, ix⟩ := fn.2.2 i hi
        exact ⟨x, trX θ θX x xθ, v, vX, ix, jc i hi,
          (src.2 x v).mpr ⟨trX θ θX x xθ, vX, gBound ix⟩⟩⟩
    obtain_dep ⟨σ, σθ, size⟩ := devlin_stage_bounded_image_size_l ZC hw limit wθ γθ vθ
      ⟨u, gBound iu⟩ trX vX src allowed ultra family power iso jG jc jr rz
    have oz := map.ordinal_l (ZFC.models_zf_l ZC) hw trX iso.transitive src dst vz (oθ.mem vθ)
    have zθ : M.mem z θ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oz oθ with eq | lt | gt'
      · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) limit.1 σθ (eq ▸ size)).elim
      · exact lt
      · obtain ⟨e, he⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (oz.transitive θ gt')
        obtain ⟨f₀, hf₀⟩ := size
        exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) limit.1 σθ (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) he hf₀)).elim
    exact oθ.transitive z zθ a az
  have eq := (ZFC.models_zf_l ZC).1.eq_of_same_members y θ (fun a => ⟨upper a, lower a⟩)
  exact eq ▸ θy

private theoremₛ devlin_original_above_omega_l
    {ω ν α A B cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν) (oγ : M.IsOrdinal γ)
    (source : J_d α A) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ') :
    M.mem ω γ := by
  have oω := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  have να : M.mem ν α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) source.1 inf.1.1 with eq | lt | gt
    · subst α
      exact (thin (ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h))).elim
    · exact (thin (ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (inf.1.1.transitive α lt))).elim
    · exact gt
  have wν : M.MemberSubset ω ν := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oω inf.1.1 with eq | lt | gt
    · intro x hx
      exact eq ▸ hx
    · exact inf.1.1.transitive ω lt
    · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw) gt inf.2).elim
  have wα := ordinal_down_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oω source.1 wν να
  obtain ⟨e, he, _⟩ := hw.1.1
  obtain ⟨V, level⟩ := ja_value_exists_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) e α
  have same := jh_value_unique_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (ja_empty_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) he level) source.2
  have wA : M.mem ω A := same ▸ ja_value_ordinals_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.1 level ω wα
  have trA := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.2
  have fix : Rd_entry_d γ γ j → False := by
    intro γγ
    have eq := elem.1.1.1.2 γ γ γ' γγ row
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) γ (eq.symm ▸ seed)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oω oγ with eq | lt | gt
  · subst γ
    exact (fix (elem.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw trA trB srcA srcB wA)).elim
  · exact lt
  · exact (fix (elem.natural_l (ZFC.models_zf_l ZC) hw trA trB srcA srcB wA γ gt)).elim

/-- 对原异层图形成同一个超幂和坍塌。所得实际箭头固定临界点以下及零型点，并移动临界点。 -/
theoremₛ sharp_devlin_stage_original_motion_l
    {ω ν α A B cA RA cB RB j γ γ' height X : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (source : J_d α A) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j)
    (stage : J_d height X) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) height) (wHeight : M.mem ω height)
    (γX : M.mem γ X) :
    ∃ P U c R G d q C T a Y f b S π γ₁,
      DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧
      Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T ∧ Wf_rel_d C T ∧ Wc_iso_d C T Y f ∧
      J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
      (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) ∧
      (∀ v, M.mem v γ → Rd_entry_d v v π) ∧ Rd_entry_d γ γ₁ π ∧ M.mem γ γ₁ ∧
      ∀ θ, M.mem θ X → Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ θ → Rd_entry_d θ θ π := by
  have wγ := devlin_original_above_omega_l ZC hw inf oγ source thin trB srcA srcB elem row seed
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.2
  obtain_dep ⟨P, U, c, R, G, d, q, C, T, a, Y, f, b, S, π,
    measure, src, family, power, wf, _, iso, layer, dst, map, graph⟩ :=
    sharp_devlin_stage_collapsed_power_l ZC hw inf oγ small source thin trB srcA srcB elem row seed
      stage reg wHeight γX
  have lower := sharp_devlin_stage_fixed_below_l ZC hw inf thin oγ small measure fixed γX trX
    src family power iso dst map graph
  obtain_dep ⟨γ₁, _, γγ₁⟩ := map.1.1.2.2 γ γX
  have moved := sharp_devlin_stage_critical_move_l ZC hw oγ measure fixed trX src family
    power iso dst map graph lower γγ₁
  refine ⟨P, U, c, R, G, d, q, C, T, a, Y, f, b, S, π, γ₁, measure, src,
    power, wf, iso, layer, dst, map, graph, lower, γγ₁, moved, ?_⟩
  intro θ θX typed
  obtain_dep ⟨y, _, θy⟩ := map.1.1.2.2 θ θX
  exact sharp_devlin_stage_zero_type_fixed_l ZC hw wγ typed trX src measure.constructible_power_l
    measure.ultra family power iso dst map graph θy

end YesMetaZFC.SetTheory.InnerModel
