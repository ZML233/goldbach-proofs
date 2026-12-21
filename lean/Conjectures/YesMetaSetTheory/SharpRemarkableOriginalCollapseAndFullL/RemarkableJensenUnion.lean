import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenCompare

/-! # Full L truth from cofinal remarkable Jensen stages -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_remarkable_source_m ZC ω κ}

noncomputable def Sharp_remarkable_jensen_stage_m.into_l {α : M.Domain}
    (stage : (Sharp_remarkable_jensen_stage_m ZC source) α) (x : stage.model.Domain) : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain :=
  ⟨x.val, ⟨α, stage.U, ⟨stage.cardinal.1.1, stage.layer⟩, x.property⟩⟩

/-- There is an uncountable cardinal above every ordinal index. -/
theoremₛ sharp_remarkable_stage_cardinal_above_l (source : Sharp_remarkable_source_m ZC ω κ)
    {x : M.Domain} (ox : M.IsOrdinal x) : ∃ a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}), M.mem x a.val := by
  have ow := source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ox ow with eq | xw | wx
  · obtain_dep ⟨a, card, wa⟩ := ZF.exists_cardinalAbove (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ow
    exact ⟨⟨a, card, wa⟩, eq.symm ▸ wa⟩
  · obtain_dep ⟨a, card, wa⟩ := ZF.exists_cardinalAbove (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ow
    exact ⟨⟨a, card, wa⟩, card.1.transitive ω wa x xw⟩
  · obtain_dep ⟨a, card, xa⟩ := ZF.exists_cardinalAbove (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ox
    exact ⟨⟨a, card, card.1.transitive x xa ω wx⟩, xa⟩

/-- Every finite tuple in (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) belongs to one actual collapse stage. -/
theoremₛ sharp_remarkable_stage_finite_cover_l (stages : (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) → (Sharp_remarkable_jensen_stage_m ZC source) a.val)
    {n : Nat} (x : Fin n → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) : ∃ a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}), ∀ i, M.mem (x i).val (stages a).U := by
  obtain_dep ⟨b, U, hU, inside⟩ := l_finite_bound_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (fun i => (x i).val) (fun i => (x i).property)
  obtain_dep ⟨a, ba⟩ := sharp_remarkable_stage_cardinal_above_l source hU.1
  exact ⟨a, fun i => jh_value_mono_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (a.property.1.1.transitive b ba) hU.2 (stages a).layer _ (inside i)⟩

private theoremₛ sharp_remarkable_stage_cover_above_l (stages : (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) → (Sharp_remarkable_jensen_stage_m ZC source) a.val)
    (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) :
    ∃ b : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}), M.MemberSubset a.val b.val ∧ M.mem x.val (stages b).U := by
  let index : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := ⟨a.val, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) a.property.1.1⟩
  let xs : Fin 2 → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := Fin.cases x (fun _ => index)
  obtain_dep ⟨b, cover⟩ := sharp_remarkable_stage_finite_cover_l stages xs
  have cut := jh_uncountable_cardinal_height_l ZC source.omega b.property.1 b.property.2 (stages b).layer
  have ab := (cut a.val).mpr ⟨cover 1, a.property.1.1⟩
  exact ⟨b, b.property.1.1.transitive a.val ab, cover 0⟩

/-- The elementary inclusions between cofinal collapse stages give elementary inclusions into (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))). -/
theoremₛ sharp_remarkable_jensen_union_elementary_l (wf : WellFounded M.mem)
    (stages : (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) → (Sharp_remarkable_jensen_stage_m ZC source) a.val) {n : Nat} (φ : Formula 1 n) :
    φ.FreeClosed → ∀ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (ρ : Env (stages a).model n),
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (stages a).into_l ρ) φ := by
  induction φ with
  | falsum => intro _ a ρ; exact Iff.rfl
  | truth => intro _ a ρ; exact Iff.rfl
  | mem s t =>
    intro _ a ρ
    have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (stages a).layer
    exact (rt_model_delta_l tr (stages a).nonempty (.mem s t) ρ).trans
      ((l_model_delta_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (.mem s t) (image_env_l (stages a).into_l ρ)).symm)
  | atom r hr ts =>
    intro _ a ρ
    have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (stages a).layer
    exact (rt_model_delta_l tr (stages a).nonempty (.atom r hr ts) ρ).trans
      ((l_model_delta_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (.atom r hr ts) (image_env_l (stages a).into_l ρ)).symm)
  | neg φ ih =>
    intro closed a ρ
    simpa only [Formula.satisfies_neg_iff] using not_congr (ih closed a ρ)
  | conj φ ψ ih jh =>
    intro closed a ρ
    simpa only [Formula.satisfies_conj_iff] using and_congr (ih closed.1 a ρ) (jh closed.2 a ρ)
  | disj φ ψ ih jh =>
    intro closed a ρ
    simpa only [Formula.satisfies_disj_iff] using or_congr (ih closed.1 a ρ) (jh closed.2 a ρ)
  | imp φ ψ ih jh =>
    intro closed a ρ
    simpa only [Formula.satisfies_imp_iff] using imp_congr (ih closed.1 a ρ) (jh closed.2 a ρ)
  | iff φ ψ ih jh =>
    intro closed a ρ
    simpa only [Formula.satisfies_iff_iff] using iff_congr (ih closed.1 a ρ) (jh closed.2 a ρ)
  | existsE φ ih =>
    intro closed a ρ
    rw [Formula.satisfies_exists_iff, Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(stages a).into_l x, ?_⟩
      simpa only [image_env_push_l] using (ih closed a (ρ.push x)).mp hx
    · rintro ⟨x, hx⟩
      obtain_dep ⟨b, sub, live⟩ := sharp_remarkable_stage_cover_above_l stages a x
      let inc := (stages a).inclusion (stages b) sub
      let η := image_env_l inc ρ
      let y : (stages b).model.Domain := ⟨x.val, live⟩
      have eta : image_env_l (stages b).into_l (η.push y) = (image_env_l (stages a).into_l ρ).push x := by
        rw [image_env_push_l]
        rfl
      have hy := (ih closed b (η.push y)).mpr (eta.symm ▸ hx)
      have localTruth := (Formula.satisfies_exists_iff η φ).mpr ⟨y, hy⟩
      have inclElem : Pe_d (M := (stages a).model) (N := (stages b).model) inc :=
        (Sharp_remarkable_jensen_stage_m.compare_l wf (stages a) (stages b) sub).1
      exact (Formula.satisfies_exists_iff ρ φ).mp ((inclElem (.existsE φ) closed ρ).mpr localTruth)
  | forallE φ ih =>
    intro closed a ρ
    rw [Formula.satisfies_forall_iff, Formula.satisfies_forall_iff]
    constructor
    · intro h x
      obtain_dep ⟨b, sub, live⟩ := sharp_remarkable_stage_cover_above_l stages a x
      let inc := (stages a).inclusion (stages b) sub
      let η := image_env_l inc ρ
      let y : (stages b).model.Domain := ⟨x.val, live⟩
      have inclElem : Pe_d (M := (stages a).model) (N := (stages b).model) inc :=
        (Sharp_remarkable_jensen_stage_m.compare_l wf (stages a) (stages b) sub).1
      have localTruth := (inclElem (.forallE φ) closed ρ).mp ((Formula.satisfies_forall_iff ρ φ).mpr h)
      have hy := (Formula.satisfies_forall_iff η φ).mp localTruth y
      have eta : image_env_l (stages b).into_l (η.push y) = (image_env_l (stages a).into_l ρ).push x := by
        rw [image_env_push_l]
        rfl
      exact eta ▸ (ih closed b (η.push y)).mp hy
    · intro h x
      apply (ih closed a (ρ.push x)).mpr
      simpa only [image_env_push_l] using h ((stages a).into_l x)

end YesMetaZFC.SetTheory.InnerModel
