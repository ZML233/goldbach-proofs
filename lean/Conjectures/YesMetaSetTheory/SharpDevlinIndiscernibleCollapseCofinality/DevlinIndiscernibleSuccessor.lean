import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleCofinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.Card.Cofinality.Composition

/-! # 一般不可分辨元的最小宏层不能为后继 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

private noncomputable def sharp_devlin_level_body_m : Formula 1 1 :=
  .conj (Formula.isTransitive .newest) (.conj (rd_step_m .newest .newest)
    (Formula.forallMem .newest js_access_s.code.erase))

private theoremₛ sharp_devlin_level_closed_l : sharp_devlin_level_body_m.FreeClosed :=
  ⟨Formula.isTransitive_freeClosed _ rfl, rd_step_m_freeClosed _ _ rfl rfl,
    ⟨rfl, rfl⟩, js_access_s.code.closed⟩

private noncomputable def sharp_devlin_level_s : Delta0UnarySchema 0 where
  code := closedₛ[sharp_devlin_level_closed_l] sharp_devlin_level_body_m
  delta0 := deltaₛ .conj (Formula.isTransitive_delta0 _)
    (.conj (rd_step_delta_l ..) (.forallMem _ js_access_s.delta0))

private theoremₛ sharp_devlin_level_background_l (K : M.Models KPi) (ρ : Env M 0) (D : M.Domain) :
    sharp_devlin_level_s.toUnarySchema.denote ρ D ↔ ∃ β, J_d β D := by
  let k := (KPi.models_iff_l.mp K).1
  have shape : Formula.satisfies (ρ.push D) (rd_step_m .newest .newest) ↔ Rd_closed_d D := by
    refine (rd_step_sat_l k (ρ.push D) .newest .newest).trans ?_
    exact ⟨fun h j a b c ha hb hc t ht => (h t).mpr (Or.inr ⟨j, a, b, c, ha, hb, hc, ht⟩),
      fun h t => ⟨Or.inl, fun ht => ht.elim id (fun ⟨j, a, b, c, ha, hb, hc, v⟩ =>
        h j a b c ha hb hc t v)⟩⟩
  have read (tr : M.TransitiveSet D) (closed : Rd_closed_d D) (x : M.Domain) :
      Formula.satisfies ((ρ.push D).push x) js_access_s.code.erase ↔ Js_access_d D x :=
    (UnarySchema.denote_iff _ _ _).symm.trans (js_access_sat_l K closed tr ρ x)
  refine (UnarySchema.read_open sharp_devlin_level_body_m sharp_devlin_level_closed_l ρ D).trans ?_
  simp only [sharp_devlin_level_body_m, Formula.satisfies_conj_iff,
    Formula.satisfies_isTransitive_iff, Formula.satisfies_forallMem_iff, shape, Definitional.Term.eval_newest]
  constructor
  · rintro ⟨tr, closed, cover⟩
    exact jc_cut_l K closed tr (fun x hx => (read tr closed x).mp (cover x hx))
  · rintro ⟨β, ord, level⟩
    have tr := jh_value_transitive_l K level
    have closed := jh_value_closed_l K ord level
    exact ⟨tr, closed, fun x hx => (read tr closed x).mpr
      (js_rep_access_l K closed (jh_order_rep_l K ord level) x hx)⟩

private theoremₛ sharp_devlin_level_local_l (K : M.Models KPi) (tr : M.TransitiveSet C)
    (ρ : Env ((rt_model_l C hn)) 0) (D : ((rt_model_l C hn)).Domain) :
    sharp_devlin_level_s.toUnarySchema.denote ρ D ↔ ∃ β, J_d β D.val := by
  let η := image_env_l (M := (rt_model_l C hn)) (N := M) Subtype.val ρ
  have slots : (image_env_l (M := (rt_model_l C hn)) (N := M) Subtype.val (ρ.push D)).bound = (η.push D.val).bound :=
    funext (Fin.cases rfl (fun i => i.elim0))
  exact (UnarySchema.denote_iff _ ρ D).trans
    ((rt_model_delta_l tr hn sharp_devlin_level_s.delta0 (ρ.push D)).trans
      ((Formula.closed_env_l _ sharp_devlin_level_s.code.closed slots).trans
        ((UnarySchema.denote_iff _ η D.val).symm.trans (sharp_devlin_level_background_l K η D.val))))

/-- 在后继宏层中，最大的 Jensen 子层由无参数图式读取。 -/
private theoremₛ sharp_devlin_predecessor_schema_l {α β D : M.Domain}
    (ob : M.IsOrdinal β) (step : M.SuccessorOf α β)
    (layer : Jh_value_d α C) (old : Jh_value_d β D) :
    let d : (rt_model_l C hn).Domain := ⟨D, jh_value_mem_l (ZF.models_kpi_l Z) step.predecessor_mem old layer⟩
    ∃ ψ : UnarySchema 0, ∀ Y, ψ.denote ⟨Fin.elim0, fun _ => d⟩ Y ↔ Y = d := by
  let d : (rt_model_l C hn).Domain := ⟨D, jh_value_mem_l (ZF.models_kpi_l Z) step.predecessor_mem old layer⟩
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  let lev := sharp_devlin_level_s.toUnarySchema
  have levelRead {n : Nat} (ρ : Env (rt_model_l C hn) (n + 1)) :
      Formula.satisfies ρ (pred_m lev Fin.elim0 .newest) ↔ ∃ γ, J_d γ (ρ.bound 0).val :=
    (pred_sat_l (rt_model_l C hn) lev ρ Fin.elim0 .newest).trans (sharp_devlin_level_local_l (ZF.models_kpi_l Z) tr _ (ρ.bound 0))
  have classify (Y : (rt_model_l C hn).Domain) (seen : ∃ γ, J_d γ Y.val) : Y = d ∨ M.mem Y.val D := by
    obtain ⟨γ, oγ, hγ⟩ := seen
    have γα : M.mem γ α := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oγ (KP.successor_isOrdinal (ZF.modelsKP Z) ob step) with eq | lt | gt
      · have hα : Jh_value_d α Y.val :=
          Eq.mp (congrArg (fun i : M.Domain => Jh_value_d i Y.val) eq) hγ
        have same : Y.val = C := jh_value_unique_l (ZF.models_kpi_l Z) hα layer
        have selfMem : M.mem C C := Eq.mp (congrArg (fun U : M.Domain => M.mem U C) same) Y.property
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) C selfMem).elim
      · exact lt
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) C (tr Y.val Y.property _ (jh_value_mem_l (ZF.models_kpi_l Z) gt layer hγ))).elim
    rcases (step γ).mp γα with lt | same
    · exact Or.inr (jh_value_mem_l (ZF.models_kpi_l Z) lt hγ old)
    · have eq : γ = β := Z.1.eq_of_same_members γ β same
      have hβ : Jh_value_d β Y.val := by
        rw [← eq]
        exact hγ
      exact Or.inl (Subtype.ext (jh_value_unique_l (ZF.models_kpi_l Z) hβ old))
  let cond : Formula 1 2 := .imp (pred_m lev Fin.elim0 .newest) (.neg (.mem (.bound 1) .newest))
  let ψ : Formula 1 1 := .conj (pred_m lev Fin.elim0 .newest) (.forallE cond)
  have ψc : ψ.FreeClosed := ⟨pred_m_freeClosed lev _ _ (fun i => i.elim0) rfl,
    ⟨pred_m_freeClosed lev _ _ (fun i => i.elim0) rfl, ⟨rfl, rfl⟩⟩⟩
  let ρ : Env (rt_model_l C hn) 0 := ⟨Fin.elim0, fun _ => d⟩
  refine ⟨⟨closedₛ[ψc] ψ⟩, fun Y => (UnarySchema.read_open ψ ψc ρ Y).trans ?_⟩
  have read : Formula.satisfies (ρ.push Y) ψ ↔ (∃ γ, J_d γ Y.val) ∧
      ∀ W : (rt_model_l C hn).Domain, (∃ γ, J_d γ W.val) → ¬ M.mem Y.val W.val := by
    refine (Formula.satisfies_conj_iff (ρ.push Y) _ _).trans (and_congr (levelRead (ρ.push Y)) ?_)
    refine (Formula.satisfies_forall_iff (ρ.push Y) cond).trans (forall_congr' fun W => ?_)
    let η := (ρ.push Y).push W
    refine (Formula.satisfies_imp_iff η _ _).trans (imp_congr (levelRead η) ?_)
    exact (Formula.satisfies_neg_iff η _).trans (not_congr (Formula.satisfies_mem_iff η (.bound 1) .newest))
  have seen : ∃ γ, J_d γ d.val := ⟨β, ob, old⟩
  refine read.trans ⟨?_, ?_⟩
  · rintro ⟨hy, max⟩
    exact (classify Y hy).elim id (fun YD => (max d seen YD).elim)
  · rintro rfl
    refine ⟨seen, fun W hW dw => ?_⟩
    rcases classify W hW with rfl | before
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) D dw
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) D (jh_value_transitive_l (ZF.models_kpi_l Z) old W.val before D dw)

/-- An uncountable regular enumeration cannot have even one coordinate in the
    final `ω` block, since its actual tail would inject into `ω`. -/
private theoremₛ sharp_devlin_uncountable_predecessor_l {ω θ α β D H E : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (ob : M.IsOrdinal β) (step : M.SuccessorOf α β) (layer : Jh_value_d α C) (old : Jh_value_d β D)
    (HC : M.MemberSubset H C) (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) : M.MemberSubset H D := by
  let ow := hw.isOrdinal (ZF.modelsKP Z)
  let oa := KP.successor_isOrdinal (ZF.modelsKP Z) ob step
  obtain_dep ⟨b, empty, _⟩ := hw.1.1
  obtain_dep ⟨D', hD'⟩ := ja_value_exists_l (ZF.models_kpi_l Z) b β
  obtain_dep ⟨C', hC'⟩ := ja_value_exists_l (ZF.models_kpi_l Z) b α
  have sameD : D' = D := jh_value_unique_l (ZF.models_kpi_l Z) (ja_empty_l (ZF.models_kpi_l Z) empty hD') old
  have sameC : C' = C := jh_value_unique_l (ZF.models_kpi_l Z) (ja_empty_l (ZF.models_kpi_l Z) empty hC') layer
  subst D'
  subst C'
  obtain_dep ⟨η, prod, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω ob
  obtain_dep ⟨σ, add, _⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) η ow
  have mult := (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow ob step).mpr ⟨η, prod, add⟩
  have oldOrd := ja_height_l Z hw ob prod hD'
  have newOrd := ja_height_l Z hw oa mult hC'
  have oη := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow ob prod
  have ord (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨i, hi, ix⟩ := en.2 x hx
    exact inc.1.2 i hi x ix
  intro t ht
  apply Classical.byContradiction
  intro out
  obtain_dep ⟨i, _, it⟩ := en.2 t ht
  obtain_dep ⟨V, G, tail, bij, _⟩ := sharp_regular_coordinate_tail_l Z reg en inc it
  have inBlock (y : M.Domain) (hy : M.mem y V) : ∃ n, M.mem n ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) y η n := by
    obtain ⟨yH, upper⟩ := (tail y).mp hy
    rcases (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow add).mp ((newOrd y).mpr ⟨HC _ yH, ord y yH⟩) with low | high
    · have tη := upper.elim (fun eq => eq.symm ▸ low) (fun ty => oη.transitive y low t ty)
      exact (out ((oldOrd t).mp tη).1).elim
    · exact high
  obtainₛ f, ff, graph := ⟪j ∈ θ ↦ n ∈ ω | n ∈ ω ∧ ∃ y ∈ V,
    Formula.satisfies_orderedPairMem_iff(j,y,G) ∧ Formula.satisfies_isOrdinalAddition_iff(y,η,n)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro j hj
    obtain_dep ⟨y, hy, jy⟩ := bij.1.1.2.2 j hj
    obtain_dep ⟨n, nw, sum⟩ := inBlock y hy
    exact ⟨n, nw, y, hy, jy, sum⟩
  case unique =>
    rintro j hj n m ⟨nw, y, hy, jy, addn⟩ ⟨mw, z, hz, jz, addm⟩
    have same := bij.1.1.1.2 j y z jy jz
    subst z
    exact ZF.ordinalAddition_right_injective Z (kp_pair_l (ZF.modelsKP Z)) oη (ow.mem nw) (ow.mem mw) addn addm
  have injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f θ ω := by
    refine ⟨ff, fun j l n jn ln => ?_⟩
    obtain_dep ⟨_, nw, y, _, jy, addy⟩ := (graph j n).mp jn
    obtain_dep ⟨_, _, z, _, lz, addz⟩ := (graph l n).mp ln
    obtain_dep ⟨_, _, unique⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) η (ow.mem nw)
    have yz : y = z := (unique y addy).trans (unique z addz).symm
    exact bij.1.2 j l y jy (yz.symm ▸ lz)
  rcases Structure.IsCardinal.eq_or_mem_of_cardinalLessOrEqual Z (kp_pair_l (ZF.modelsKP Z)) card.1
      (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw) ⟨f, injection⟩ with eq | lt
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) ω (eq ▸ card.2)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) ω (ow.transitive θ lt ω card.2)

/-- The first general Jensen candidate has a limit index. The contradiction
    at a successor transfers the same entire enumeration and its original truth. -/
theoremₛ sharp_devlin_indiscernible_minimum_limit_l {ω θ α : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (oα : M.IsOrdinal α) (initial : Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ α) :
    ∃ a, M.IsLimitOrdinal a ∧ Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ a ∧
      ∀ β, M.mem β a → ¬ Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ β := by
  obtain_dep ⟨a, valid, least⟩ := sharp_devlin_indiscernible_minimum_l Z oα initial
  have candidate := valid
  obtain_dep ⟨oa, A, H, E, c, R, b, layer, src, bA, empty, sub, bij, inc, ind⟩ := valid
  refine ⟨a, ?_, candidate, least⟩
  rcases oa.classify Z.1 with zero | ⟨β, ob, step⟩ | limit
  · exact (jh_zero_l (ZF.models_kpi_l Z) zero layer b bA).elim
  · obtain_dep ⟨D, old⟩ := jh_value_exists_l (ZF.models_kpi_l Z) β
    have trA := jh_value_transitive_l (ZF.models_kpi_l Z) layer
    have trD := jh_value_transitive_l (ZF.models_kpi_l Z) old
    let ha : Nonempty {x // M.mem x A} := ⟨⟨b, bA⟩⟩
    let N := rt_model_l A ha
    let d : N.Domain := ⟨D, jh_value_mem_l (ZF.models_kpi_l Z) step.predecessor_mem old layer⟩
    obtain_dep ⟨φ, unique⟩ := sharp_devlin_predecessor_schema_l (hn := ha) Z ob step layer old
    have subD := sharp_devlin_uncountable_predecessor_l Z hw card reg ob step layer old sub bij inc
    have ord (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
      obtain_dep ⟨i, hi, ix⟩ := bij.2 x hx
      exact inc.1.2 i hi x ix
    obtain_dep ⟨i, hi⟩ := reg.isLimitOrdinal.2.1
    obtain_dep ⟨x, hx, _⟩ := bij.1.1.2.2 i hi
    have xD := subD x hx
    let hd : Nonempty {x // M.mem x D} := ⟨⟨x, xD⟩⟩
    have native : SharpTupleIndiscernible_d (fun x : N.Domain => M.mem x.val H) :=
      sharp_devlin_indiscernible_native_l (hn := ha) Z hw trA src bA empty sub ord ind
    have restricted : SharpTupleIndiscernible_d (fun x : (rt_model_l D hd).Domain => M.mem x.val H) :=
      sharp_devlin_indiscernible_restrict_l (hn := ha) (ZF.modelsKP Z) trA ord native d trD hd
        (V := H) (fun _ h => h) (Fin.elim0 : Fin 0 → N.Domain)
        (fun j => j.elim0) (fun j => j.elim0) φ unique
    obtain_dep ⟨q, qD, first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨x, xD⟩
    have qEmpty (z : M.Domain) : ¬ M.mem z q := fun zq => first z (trD q qD z zq) zq
    obtain_dep ⟨e, S, model, read⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := D) ⟨q, qD⟩
    have target : Smem_d (kp_pair_l (ZF.modelsKP Z)) e D S := ⟨model, read⟩
    have lower := sharp_devlin_indiscernible_internal_l (hn := hd) Z hw standard trD target qD qEmpty subD restricted
    exact (least β step.predecessor_mem ⟨ob, D, H, E, e, S, q, old, target, qD, qEmpty,
      subD, bij, inc, lower⟩).elim
  · exact limit

end YesMetaZFC.SetTheory.InnerModel
