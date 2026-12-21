import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefStandard
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 带谓词 Def 后继沿满成员嵌入的绝对性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theoremₛ jpdef_expanded_exists_l (Z : M.Models ZF)
    {ω U T D : M.Domain} (ne : Nonempty {x : M.Domain // M.mem x U})
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (mark : M.MemberSubset T U)
    (step : Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω U T D)
    {d} (φ : LpExpandedFormula (d + 1)) (closed : φ.FreeClosed)
    (ρ : Env (rt_model_l U ne) d) :
    ∃ Y, M.mem Y D ∧ ∀ x : M.Domain, M.mem x Y ↔
      ∃ hx : M.mem x U, lp_expanded_satisfies_l
        (fun y : (rt_model_l U ne).Domain => M.mem y.val T) (ρ.push ⟨x, hx⟩) φ := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨c, R, spec⟩ := spred_exists_l I Z (ne.elim fun x => ⟨x.val, x.property⟩) mark
  let C := smdl_structure_l I (R := R) spec.1.2.1
  let η : Env C d := ⟨ρ.bound, ρ.free⟩
  let f := lp_expanded_to_diagonal_m φ
  have cf := lp_expanded_to_diagonal_closed_l φ closed
  let ψ : UnarySchema d := ⟨closedₛ[cf] f⟩
  obtain_dep ⟨Y, hY, cut⟩ := jpdef_formula_exists_l Z hw tr step spec ψ η
  refine ⟨Y, hY, fun x => (cut x).trans (exists_congr fun hx => ?_)⟩
  exact (UnarySchema.read_open f cf η ⟨x, hx⟩).trans
    (jpdef_expanded_read_l Z ne tr spec φ (ρ.push ⟨x, hx⟩))

section Image

variable (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
variable (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
variable {U T : M.Domain}
variable (ne : Nonempty {x : M.Domain // M.mem x U})
variable (nt : Nonempty {y : N.Domain // N.mem y (e U)})

private def jpdef_carrier_map_l (x : ((rt_model_l U ne)).Domain) : ((rt_model_l (e U) nt)).Domain :=
  ⟨e x.val, (full U (e x.val)).mpr ⟨x.val, x.property, rfl⟩⟩

private theorem jpdef_carrier_onto_l :
    Function.Surjective (jpdef_carrier_map_l e full ne nt) := by
  intro y
  obtain ⟨x, hx, eq⟩ := (full U y.val).mp y.property
  exact ⟨⟨x, hx⟩, Subtype.ext eq⟩

include full in
private theorem jpdef_transitive_image_l (tr : M.TransitiveSet U) : N.TransitiveSet (e U) := by
  intro y hy x hx
  obtain ⟨b, hb, rfl⟩ := (full U y).mp hy
  obtain ⟨a, ha, rfl⟩ := (full b x).mp hx
  exact (full U (e a)).mpr ⟨a, tr b hb a ha, rfl⟩


include Z W inj in
private theoremₛ jpdef_carrier_truth_l (tr : M.TransitiveSet U)
    {d} (φ : LpExpandedFormula d) (ρ : Env ((rt_model_l U ne)) d) :
    lp_expanded_satisfies_l ((fun x : ((rt_model_l U ne)).Domain => M.mem x.val T)) ρ φ ↔
      lp_expanded_satisfies_l ((fun y : ((rt_model_l (e U) nt)).Domain => N.mem y.val (e T))) (image_env_l ((jpdef_carrier_map_l e full ne nt)) ρ) φ := by
  let S := lp_predicate_expansion_l ((rt_model_l U ne)) ((fun x : ((rt_model_l U ne)).Domain => M.mem x.val T))
  let C := lp_predicate_expansion_l ((rt_model_l (e U) nt)) ((fun y : ((rt_model_l (e U) nt)).Domain => N.mem y.val (e T)))
  have rel (x y : S.Domain) : S.mem x y ↔ C.mem (((jpdef_carrier_map_l e full ne nt)) x) (((jpdef_carrier_map_l e full ne nt)) y) := by
    change (M.mem x.val y.val ∨ x = y ∧ M.mem x.val T) ↔
      (N.mem (e x.val) (e y.val) ∨ ((jpdef_carrier_map_l e full ne nt)) x = ((jpdef_carrier_map_l e full ne nt)) y ∧ N.mem (e x.val) (e T))
    have eq : x = y ↔ ((jpdef_carrier_map_l e full ne nt)) x = ((jpdef_carrier_map_l e full ne nt)) y := by
      constructor
      · exact congrArg ((jpdef_carrier_map_l e full ne nt))
      · intro eq
        exact Subtype.ext (inj (congrArg Subtype.val eq))
    exact or_congr (KP.kp_mem_image_l e inj full).symm
      (and_congr eq (KP.kp_mem_image_l e inj full).symm)
  have source := lp_expanded_to_diagonal_sat_l ((fun x : ((rt_model_l U ne)).Domain => M.mem x.val T))
    (fun x y => lp_mem_asymm_l Z (x := x.val) (y := y.val))
    (rt_model_ext_l Z.1 tr ne) φ ρ
  have target := lp_expanded_to_diagonal_sat_l ((fun y : ((rt_model_l (e U) nt)).Domain => N.mem y.val (e T)))
    (fun x y => lp_mem_asymm_l W (x := x.val) (y := y.val))
    (rt_model_ext_l W.1 (jpdef_transitive_image_l e full tr) nt) φ (image_env_l ((jpdef_carrier_map_l e full ne nt)) ρ)
  exact source.symm.trans ((formula_image_l (M := S) (N := C) ((jpdef_carrier_map_l e full ne nt))
    (jpdef_carrier_onto_l e full ne nt) rel (lp_expanded_to_diagonal_m φ)
    (lp_expanded_diagonal_env_l ((fun x : ((rt_model_l U ne)).Domain => M.mem x.val T)) ρ)).trans target)

include Z W inj in
private theoremₛ jpdef_carrier_cut_l (tr : M.TransitiveSet U)
    {Y : M.Domain} {d} (φ : LpExpandedFormula (d + 1)) (ρ : Env ((rt_model_l U ne)) d)
    (cut : ∀ x : M.Domain, M.mem x Y ↔
      ∃ hx : M.mem x U, lp_expanded_satisfies_l ((fun x : ((rt_model_l U ne)).Domain => M.mem x.val T)) (ρ.push ⟨x, hx⟩) φ)
    (y : N.Domain) : N.mem y (e Y) ↔
      ∃ hy : N.mem y (e U),
        lp_expanded_satisfies_l ((fun y : ((rt_model_l (e U) nt)).Domain => N.mem y.val (e T))) ((image_env_l ((jpdef_carrier_map_l e full ne nt)) ρ).push ⟨y, hy⟩) φ := by
  have sat (x : ((rt_model_l U ne)).Domain) : lp_expanded_satisfies_l ((fun x : ((rt_model_l U ne)).Domain => M.mem x.val T)) (ρ.push x) φ ↔
      lp_expanded_satisfies_l ((fun y : ((rt_model_l (e U) nt)).Domain => N.mem y.val (e T))) ((image_env_l ((jpdef_carrier_map_l e full ne nt)) ρ).push (((jpdef_carrier_map_l e full ne nt)) x)) φ := by
    simpa only [image_env_push_l] using jpdef_carrier_truth_l Z W e inj full ne nt tr φ (ρ.push x)
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (full Y y).mp hy
    obtain ⟨xu, read⟩ := (cut x).mp hx
    exact ⟨(((jpdef_carrier_map_l e full ne nt)) ⟨x, xu⟩).property, (sat ⟨x, xu⟩).mp read⟩
  · rintro ⟨hy, read⟩
    obtain ⟨x, xu, rfl⟩ := (full U y).mp hy
    exact (full Y (e x)).mpr ⟨x, (cut x).mpr ⟨xu, (sat ⟨x, xu⟩).mpr read⟩, rfl⟩

include inj full ne nt in
private theoremₛ jpdef_nonempty_image_l (wf : WellFounded M.mem) (wt : WellFounded N.mem)
    {ω D : M.Domain} {D' : N.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (tr : M.TransitiveSet U) (mark : M.MemberSubset T U)
    (step : Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω U T D)
    (step' : Jpdef_step_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e U) (e T) D') :
    e D = D' := by
  classical
  have read (Y : M.Domain) := jpdef_mem_iff_expanded_l Z ne wf hw tr mark (Y := Y) step
  have read' (Y : N.Domain) := jpdef_mem_iff_expanded_l W nt wt hw'
    (jpdef_transitive_image_l e full tr) (KP.kp_sub_image_l e full mark) (Y := Y) step'
  apply W.1.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain ⟨Y, hY, rfl⟩ := (full D y).mp hy
    obtain_dep ⟨d, φ, ρ, closed, cut⟩ := (read Y).mp hY
    exact (read' (e Y)).mpr ⟨d, φ, image_env_l ((jpdef_carrier_map_l e full ne nt)) ρ, closed,
      jpdef_carrier_cut_l Z W e inj full ne nt tr φ ρ cut⟩
  · intro hy
    obtain_dep ⟨d, φ, η, closed, cut⟩ := (read' y).mp hy
    have onto := jpdef_carrier_onto_l e full ne nt
    let g (x : ((rt_model_l (e U) nt)).Domain) := Classical.choose (onto x)
    have section_eq (x : ((rt_model_l (e U) nt)).Domain) : ((jpdef_carrier_map_l e full ne nt)) (g x) = x := Classical.choose_spec (onto x)
    let ρ : Env ((rt_model_l U ne)) d := ⟨fun i => g (η.bound i), fun i => g (η.free i)⟩
    have image : image_env_l ((jpdef_carrier_map_l e full ne nt)) ρ = η := by
      cases η with
      | mk b r =>
        change Env.mk (fun i => ((jpdef_carrier_map_l e full ne nt)) (g (b i))) (fun i => ((jpdef_carrier_map_l e full ne nt)) (g (r i))) = Env.mk b r
        rw [Env.mk.injEq]
        exact ⟨funext fun i => section_eq (b i), funext fun i => section_eq (r i)⟩
    obtain_dep ⟨Y, hY, defined⟩ := jpdef_expanded_exists_l Z ne hw tr mark step φ closed ρ
    have transported := jpdef_carrier_cut_l Z W e inj full ne nt tr φ ρ defined
    rw [image] at transported
    have same : e Y = y := W.1.eq_of_same_members _ _
      (fun t => (transported t).trans (cut t).symm)
    exact (full D y).mpr ⟨Y, hY, same⟩

end Image

/-- 在两端外部良基的 ZF 结构之间，满成员嵌入把实际 Def 后继送到同一个 Def 后继。
空载体的单点后继也由同一结论覆盖。 -/
theoremₛ jpdef_step_full_image_l (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (wf : WellFounded M.mem) (wt : WellFounded N.mem)
    {ω U T D : M.Domain} (hw : M.IsOmega ω) (tr : M.TransitiveSet U)
    (mark : M.MemberSubset T U) (step : Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω U T D) :
    Jpdef_step_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e U) (e T) (e D) := by
  obtain ⟨ω', hw'⟩ := ZF.exists_omega W
  have sameω := KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP W) e inj full hw hw'
  have imageω : N.IsOmega (e ω) := sameω.symm ▸ hw'
  obtain ⟨E, hE⟩ := jpdef_exists_l W (e ω) (e U) (e T)
  have same : e D = E := by
    by_cases ne : Nonempty {x : M.Domain // M.mem x U}
    · have nt : Nonempty {y : N.Domain // N.mem y (e U)} :=
        ne.elim fun x => ⟨⟨e x.val, (full U (e x.val)).mpr ⟨x.val, x.property, rfl⟩⟩⟩
      exact jpdef_nonempty_image_l Z W e inj full ne nt wf wt hw imageω tr mark step hE
    · have em (x : M.Domain) (hx : M.mem x U) : False := ne ⟨⟨x, hx⟩⟩
      have en (y : N.Domain) (hy : N.mem y (e U)) : False :=
        ((full U y).mp hy).elim fun x h => em x h.1
      apply W.1.eq_of_same_members
      intro y
      refine (full D y).trans ((show (∃ x, M.mem x D ∧ e x = y) ↔ y = e U from ?_).trans
        (jpdef_empty_carrier_l W en hE).symm)
      constructor
      · rintro ⟨x, hx, eq⟩
        exact eq.symm.trans (congrArg e ((jpdef_empty_carrier_l Z em step).mp hx))
      · rintro rfl
        exact ⟨U, (jpdef_empty_carrier_l Z em step).mpr rfl, rfl⟩
  exact same.symm ▸ hE

end YesMetaZFC.SetTheory.InnerModel
