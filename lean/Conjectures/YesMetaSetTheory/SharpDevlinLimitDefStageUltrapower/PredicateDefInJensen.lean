import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefCongruence
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefValueImage
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.SetPredicateDef

/-! # 带谓词 Def 层属于 Jensen 并类 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

include Z in
private theoremₛ lp_level_member_l {a C : M.Domain} (oa : M.IsOrdinal a)
    (hC : Jp_value_d P ρ a C) : Lp_d P ρ C := by
  obtain_dep ⟨b, ob, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain ⟨D, hD⟩ := jp_value_exists_l Z P ρ ob
  obtain_dep ⟨A, step, _⟩ := jp_successor_l ((ZF.models_kpi_l Z)) oa next hC hD
  have inside := (ja_step_spec_l ((ZF.models_kpi_l Z)) step).2.2
  exact ⟨b, D, ob, hD, inside⟩

private theoremₛ lp_def_history_trace_l {a R : M.Domain} {ω : M.Domain}
    (hr : ∀ U, M.mem U R ↔ ∃ i, M.mem i a ∧ Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω i U)
    (members : ∀ U, M.mem U R → Lp_d P ρ U) :
    ∃ T, Lp_d P ρ T ∧ ∀ i U, M.mem i a → Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω i U →
      ∀ x, M.mem x U → (P.denote ρ x ↔ M.mem x T) := by
  obtain_dep ⟨b, C, ob, hC, cover⟩ := lp_bound_l Z (φ := P) (ρ := ρ) members
  have lc := lp_level_member_l Z P ρ ob hC
  obtain_dep ⟨T, hT, trace⟩ := lp_predicate_trace_l ((ZF.models_kpi_l Z)) lc
  obtain_dep ⟨A, layer, _⟩ := hC
  have trans := ja_value_trans_l ((ZF.models_kpi_l Z)) layer
  refine ⟨T, hT, fun i U ia hU x xu => ?_⟩
  have uc := cover U ((hr U).mpr ⟨i, ia, hU⟩)
  exact ((trace x).trans (and_iff_right (trans U uc x xu))).symm

private theoremₛ lp_def_set_value_l {T ω a X : M.Domain} (hT : Lp_d P ρ T) (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (hX : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) lp_set_membership_schema (lp_set_membership_env_l T) ω a X) :
    Lp_d P ρ X := by
  let W := lp_model_zf_l Z (φ := P) (ρ := ρ)
  let e : ((lp_model_l Z P ρ)).Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full (x : ((lp_model_l Z P ρ)).Domain) (y : M.Domain) :
      M.mem y (e x) ↔ ∃ t, ((lp_model_l Z P ρ)).mem t x ∧ e t = y :=
    ⟨fun xy => ⟨⟨y, lp_transitive_l ((ZF.models_kpi_l Z)) x.property xy⟩, xy, rfl⟩,
      fun ⟨t, tx, eq⟩ => eq ▸ tx⟩
  let i : ((lp_model_l Z P ρ)).Domain := ⟨a, lp_ordinal_l Z oa⟩
  have oi : ((lp_model_l Z P ρ)).IsOrdinal i :=
    (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj full).mpr oa
  obtain ⟨ν, hv⟩ := ZF.exists_omega W
  have sameω := KP.kp_omega_image_eq_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj full hv hw
  let S : ((lp_model_l Z P ρ)).Domain := ⟨T, hT⟩
  have agree (x : ((lp_model_l Z P ρ)).Domain) :
      lp_set_membership_schema.denote (lp_set_membership_env_l S) x ↔
        lp_set_membership_schema.denote (lp_set_membership_env_l T) (e x) :=
    (lp_set_membership_sat_l S x).trans (lp_set_membership_sat_l T (e x)).symm
  obtain ⟨U, hU⟩ := jpdef_value_exists_l W lp_set_membership_schema (lp_set_membership_env_l S) ν oi
  have target : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) lp_set_membership_schema (lp_set_membership_env_l T)
      (e ν) (e i) X := sameω.symm ▸ hX
  have image := jpdef_value_image_zf_l W Z e inj full
    lp_set_membership_schema (lp_set_membership_env_l S)
    lp_set_membership_schema (lp_set_membership_env_l T) agree hv hU
  have eq := jpdef_value_unique_l Z lp_set_membership_schema (lp_set_membership_env_l T) image target
  exact eq ▸ U.property

/-- 对实际 Def 层的背景公式作成员归纳，得到每一层都属于同一谓词的 Jensen 并类。 -/
theoremₛ jpdef_value_in_lp_zf_l {ω a X : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hX : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a X) :
    Lp_d P ρ X := by
  let p (i : Fin n) : Term (n + 3) := .bound i.succ.succ.succ
  let value := jpdef_value_m (𝒞 := kpair_convention_l) P p (.bound 2) (.bound 1) .newest
  let body : Formula 1 (n + 2) :=
    .imp (KP.ord0_m .newest) (.forallE (.imp value (lp_m P p .newest)))
  have closed : body.FreeClosed := ⟨KP.ord0_m_freeClosed _ rfl,
    jpdef_value_m_freeClosed P p _ _ _ (fun _ => rfl) rfl rfl rfl,
    lp_m_freeClosed P p _ (fun _ => rfl) rfl⟩
  let φ : UnarySchema (n + 1) := ⟨closedₛ[closed] body⟩
  let η := ρ.push ω
  have read (b : M.Domain) : φ.denote η b ↔
      (M.IsOrdinal b → ∀ U, Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b U → Lp_d P ρ U) := by
    refine (UnarySchema.read_open body closed η b).trans ?_
    simp only [body, value, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      KP.ord0_sat_l (ZF.modelsKP Z), jpdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1, lp_sat_l (ZF.modelsKP Z)] <;> rfl
  have step (b : M.Domain) (ih : ∀ c, M.mem c b → φ.denote η c) : φ.denote η b := by
    apply (read b).mpr
    intro ob U hU
    obtain ⟨R, hr⟩ := jpdef_value_range_l Z P ρ hU
    have inside (V : M.Domain) (vr : M.mem V R) : Lp_d P ρ V := by
      obtain ⟨c, cb, hV⟩ := (hr V).mp vr
      exact (read c).mp (ih c cb) (ob.mem cb) V hV
    obtain_dep ⟨T, hT, trace⟩ := lp_def_history_trace_l Z P ρ hr inside
    have bySet := jpdef_value_congr_zf_l Z P ρ lp_set_membership_schema (lp_set_membership_env_l T)
      hU (fun c V cb hV x hx => (trace c V cb hV x hx).trans (lp_set_membership_sat_l T x).symm)
    exact lp_def_set_value_l Z P ρ hT hw ob bySet
  exact (read a).mp ((KPi.models_iff_l.mp ((ZF.models_kpi_l Z))).2 φ η step a) oa X hX

theoremₛ jpdef_value_in_lp_l (_wf : WellFounded M.mem) {ω a X : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hX : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a X) :
    Lp_d P ρ X :=
  jpdef_value_in_lp_zf_l Z P ρ hw oa hX

/-- 传递性把实际 Def 层的每一元素放入同一谓词的 Jensen 并类。 -/
theoremₛ jpdef_member_in_lp_zf_l {ω a X x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hX : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a X)
    (hx : M.mem x X) : Lp_d P ρ x :=
  lp_transitive_l ((ZF.models_kpi_l Z)) (jpdef_value_in_lp_zf_l Z P ρ hw oa hX) hx

theoremₛ jpdef_member_in_lp_l (_wf : WellFounded M.mem) {ω a X x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hX : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a X)
    (hx : M.mem x X) : Lp_d P ρ x :=
  jpdef_member_in_lp_zf_l Z P ρ hw oa hX hx

/-- 集合谓词的 Def 层属于同一集合谓词的 Jensen 并类。 -/
theoremₛ jpdef_value_in_ja_l (_wf : WellFounded M.mem) {ω a X : M.Domain} (A : M.Domain)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (hX : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) lp_set_membership_schema (lp_set_membership_env_l A) ω a X) :
    Ja_member_d A X :=
  (lp_set_membership_iff_l ((ZF.models_kpi_l Z)) A X).mp
    (jpdef_value_in_lp_zf_l Z lp_set_membership_schema (lp_set_membership_env_l A) hw oa hX)

end YesMetaZFC.SetTheory.InnerModel
