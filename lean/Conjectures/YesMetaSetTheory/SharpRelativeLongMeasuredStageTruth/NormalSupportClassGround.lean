import Conjectures.YesMetaSetTheory.SharpNormalSupportGroundHeight.NormalSupportGroundHeight
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportGroundFixed
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportSourceComparison

/-! # Coherent ground values in finite-support rank collapses -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- One rank source, its actual finite-support collapse, and the ground graph. -/
structure Nm_class_stage_m (ω κ ℓ U : M.Domain) where
  index : M.Domain
  source : M.Domain
  target : M.Domain
  sourceCode : M.Domain
  sourceRelation : M.Domain
  targetCode : M.Domain
  targetRelation : M.Domain
  samples : M.Domain
  functions : M.Domain
  diagonal : M.Domain
  projection : M.Domain
  collapse : M.Domain
  graph : M.Domain
  criticalImage : M.Domain
  rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) index source
  space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ samples
  functionSpace : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) functions samples source
  equalRows : ∀ x y, Rd_entry_d x y diagonal ↔ M.mem x source ∧ x = y
  stage : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U functions diagonal projection collapse target targetCode targetRelation
  target_transitive : M.TransitiveSet target
  source_model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) sourceCode source sourceRelation
  target_model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) targetCode target targetRelation
  elementary : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω sourceCode targetCode source target graph
  critical_row : Rd_entry_d κ criticalImage graph
  covers_length : M.MemberSubset ℓ criticalImage
  ground : ∀ x t y, M.mem x source → Nm_term_d (ZFC.models_zf_l C) ω ℓ functions t → Nm_ground_term_d samples x t →
    (Rd_entry_d x y graph ↔ Nm_stage_value_d projection collapse t y)

variable {ω κ ℓ U : M.Domain}

/-- Every finite list of source objects lies in a rank admitting the original support collapse. -/
theoremₛ nm_class_stage_cover_l (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (above : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ) (measure : Nm_measure_d κ U)
    (xs : List M.Domain) :
    ∃ stage : Nm_class_stage_m C ω κ ℓ U, ∀ x ∈ xs, M.mem x stage.source := by
  obtain_dep ⟨A, cover⟩ := kp_finite_cover_l (ZF.modelsKP (ZFC.models_zf_l C)) (κ :: xs)
  obtain_dep ⟨α, X, rank, hAX⟩ := ZF.v_cover_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) A
  have tr := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rank
  have inside x (hx : x ∈ κ :: xs) := tr A hAX x (cover x hx).2
  have kX := inside κ (List.mem_cons_self ..)
  obtain_dep ⟨c, R, source⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ⟨κ, kX⟩
  obtain_dep ⟨S, G, D, q, f, Y, d, K, j, b, space, funs, stage, diag, yt, dst, map, row, _, covers, ground⟩ :=
    nm_support_ground_height_l C hw card above lim measure tr kX source
  refine ⟨⟨α, X, Y, c, R, d, K, S, G, D, q, f, j, b, rank, space, funs, diag, stage,
    yt, source, dst, map, row, covers, ground⟩, ?_⟩
  exact fun x hx => inside x (List.mem_cons_of_mem _ hx)

namespace Nm_class_stage_m

variable {C} (A : Nm_class_stage_m C ω κ ℓ U)

theoremₛ source_transitive_l : M.TransitiveSet A.source := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A.rank

theoremₛ target_live_l : M.mem A.criticalImage A.target := A.elementary.1.1.output_mem_of_pairMember A.critical_row

/-- Every original valid term has a value in its actual collapse. -/
theoremₛ value_l {t : M.Domain} (term : Nm_term_d (ZFC.models_zf_l C) ω ℓ A.functions t) :
    ∃ x, M.mem x A.target ∧ Nm_stage_value_d A.projection A.collapse t x := by
  obtain_dep ⟨_, _, _, _, _, _, terms, _, _, quot, _, _, _, _, bij, _⟩ := A.stage
  obtain_dep ⟨b, hb, tb⟩ := quot.projection.function.2.1 t ((terms t).mpr term)
  obtain_dep ⟨x, hx, bx⟩ := bij.1.1.2.2 b hb
  exact ⟨x, hx, b, tb, bx⟩

/-- The actual quotient and collapse graphs supply an original term for every target element. -/
theoremₛ term_l {x : M.Domain} (hx : M.mem x A.target) :
    ∃ t, Nm_term_d (ZFC.models_zf_l C) ω ℓ A.functions t ∧ Nm_stage_value_d A.projection A.collapse t x := by
  obtain_dep ⟨_, _, _, _, _, _, terms, _, _, quot, _, _, _, _, bij, _⟩ := A.stage
  obtain_dep ⟨b, hb, bx⟩ := bij.2 x hx
  obtain_dep ⟨t, tb⟩ := (quot.projection.range b).mp hb
  exact ⟨t, (terms t).mp (quot.projection.function.bound_l tb).1, b, tb, bx⟩

theoremₛ mem_of_edge_l (hw : M.IsOmega ω) {x y t u : M.Domain}
    (tx : Nm_stage_value_d A.projection A.collapse t x)
    (uy : Nm_stage_value_d A.projection A.collapse u y)
    (edge : ∃ H, M.mem H U ∧ Nm_edge_d (ZFC.models_zf_l C) H t u) : M.mem x y := by
  obtain_dep ⟨_, _, _, _, _, _, _, read, _, quot, model, _, _, _, _, iso⟩ := A.stage
  obtain_dep ⟨a, ta, ax⟩ := tx
  obtain_dep ⟨b, ub, by₀⟩ := uy
  have live := (read t u).mpr ⟨(quot.projection.function.bound_l ta).1,
    (quot.projection.function.bound_l ub).1, edge⟩
  exact ((A.target_model.2 x y).mp ((iso.relation_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw model A.target_model.1 ax by₀).mp
    ((quot.membership t u a b ta ub).mpr live))).2.2

/-- The sample spaces agree because they have exactly the same function graphs. -/
theoremₛ samples_eq_l (B : Nm_class_stage_m C ω κ ℓ U) : A.samples = B.samples :=
  (ZFC.models_zf_l C).1.eq_of_same_members A.samples B.samples fun x => (A.space x).trans (B.space x).symm

theoremₛ term_mono_l (B : Nm_class_stage_m C ω κ ℓ U) (sub : M.MemberSubset A.source B.source)
    {t : M.Domain} (term : Nm_term_d (ZFC.models_zf_l C) ω ℓ A.functions t) : Nm_term_d (ZFC.models_zf_l C) ω ℓ B.functions t := by
  have funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) B.functions A.samples B.source := (A.samples_eq_l B).symm ▸ B.functionSpace
  exact nm_term_source_mono_l (ZFC.models_zf_l C) A.functionSpace funs sub term

theoremₛ ground_agrees_l (B : Nm_class_stage_m C ω κ ℓ U) (hw : M.IsOmega ω)
    (oκ : M.IsOrdinal κ) (above : M.mem ω κ) (oℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (sub : M.MemberSubset A.source B.source) {x y z : M.Domain}
    (xy : Rd_entry_d x y A.graph) (xz : Rd_entry_d x z B.graph) : y = z :=
  nm_stage_source_ground_agrees_l C hw oκ above oℓ measure A.space B.space A.functionSpace B.functionSpace
    sub A.source_transitive_l A.target_transitive B.target_transitive A.target_model B.target_model
    A.equalRows B.equalRows A.stage B.stage A.ground B.ground
    (A.elementary.1.1.input_mem_of_pairMember xy) xy xz

private theorem ground_eval_eq_l {t p x y : M.Domain} (term : Nm_term_d (ZFC.models_zf_l C) ω ℓ A.functions t)
    (ground : Nm_ground_term_d A.samples x t) (eval : Nm_eval_d p t y) : y = x := by
  obtain_dep ⟨f, s, pair, const, _⟩ := ground
  obtain_dep ⟨g, v, b, pair', row, _⟩ := eval
  obtain_dep ⟨h, w, _, pair'', hh, _, _, _⟩ := term
  have ff := (A.functionSpace f).mp ((kpair_injective_l M pair'' pair).1 ▸ hh)
  have by₀ : Rd_entry_d b y f := (kpair_injective_l M pair' pair).1 ▸ row
  exact ff.1.2 b y x by₀ (const b (ff.input_mem_of_pairMember by₀))

/-- Each element of the smaller collapse belongs to the ground image of its entire source. -/
theoremₛ member_ground_source_l (B : Nm_class_stage_m C ω κ ℓ U) (hw : M.IsOmega ω)
    (oκ : M.IsOrdinal κ) (above : M.mem ω κ) (oℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    {y z : M.Domain} (hy : M.mem y A.target) (row : Rd_entry_d A.source z B.graph) : M.mem y z := by
  have live := B.elementary.1.1.input_mem_of_pairMember row
  have sub := B.source_transitive_l A.source live
  obtain_dep ⟨t, ht, ty⟩ := A.term_l hy
  obtain_dep ⟨y', _, ty'⟩ := B.value_l (A.term_mono_l B sub ht)
  have yy' := nm_stage_source_agrees_l C hw oκ above oℓ measure A.space B.space A.functionSpace B.functionSpace
    sub A.source_transitive_l A.target_transitive B.target_transitive A.target_model B.target_model
    A.equalRows B.equalRows A.stage B.stage ht ty ty'
  obtain_dep ⟨u, hu, ground⟩ := nm_ground_term_l (ZFC.models_zf_l C) (ℓ := ℓ) hw B.functionSpace live
  have uz := (B.ground A.source u z live hu ground).mp row
  have ⟨f, s, _, ts, _, _, _, _⟩ := ht
  have ⟨g, w, uw, _, _⟩ := ground
  have edge : Nm_edge_d (ZFC.models_zf_l C) κ t u := ⟨f, s, g, w, ts, uw, fun p _ _ _ a b ta ub => by
    have ha := nm_eval_mem_l (ZFC.models_zf_l C) A.functionSpace ht ta
    exact (B.ground_eval_eq_l hu ground ub).symm ▸ ha⟩
  exact yy'.symm ▸ B.mem_of_edge_l hw ty' uz ⟨κ, measure.ultra.1.2.1, edge⟩

/-- Low-rank fixed values use the original collapse and its own empty-support graph. -/
theoremₛ fixed_l (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (above : M.mem ω κ)
    (oℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U) {V x : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ V) (hx : M.mem x A.source) (low : M.mem x V) : Rd_entry_d x x A.graph :=
  nm_stage_ground_fixed_l C hw oκ above oℓ measure A.space A.functionSpace A.source_transitive_l
    A.source_model A.equalRows A.stage A.elementary A.ground rank x hx low

end Nm_class_stage_m

end YesMetaZFC.SetTheory.LargeCardinal
