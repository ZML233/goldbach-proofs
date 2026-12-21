import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefDecode
import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateDefSuccessor

/-! # 带谓词 Def 后继的标准公式刻画 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section Nonempty
variable {U T : M.Domain} (ne : Nonempty {x : M.Domain // M.mem x U})

private theoremₛ jpdef_witness_formula_l (wf : WellFounded M.mem)
    {ω c R a n F r i u s p : M.Domain} (hw : M.IsOmega ω)
    (spec : Spred_d ((kp_pair_l (ZF.modelsKP Z))) c U T R) (code : Sformula_d ((kp_pair_l (ZF.modelsKP Z))) ω a n F r)
    (hi : M.mem i ω) (hu : M.mem u U) (hp : M.mem p ω)
    (params : M.IsSetFunctionFromTo ((kp_pair_l (ZF.modelsKP Z))) s p U) :
    ∃ (d : Nat) (φ : LpExpandedFormula (d + 1)) (ρ : Env ((rt_model_l (M := M) U ne)) d), φ.FreeClosed ∧
      ∀ x : ((rt_model_l (M := M) U ne)).Domain, Ssk_wit_d ((kp_pair_l (ZF.modelsKP Z))) ω c U u a i s x.val ↔
        lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) (ρ.push x) φ := by
  classical
  obtain_dep ⟨E, space, _⟩ := senv_space_l ((kp_pair_l (ZF.modelsKP Z))) Z ω spec.1.2.1
  obtain_dep ⟨d, v, φ, vw, closed, read⟩ :=
    jpdef_program_formula_l Z ne wf hw spec space code.2.1 code.2.2
  obtain_dep ⟨f, fill, fn⟩ := senv_fill_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z params hu
  obtain_dep ⟨values, rows⟩ := Classical.axiomOfChoice (fun k : Fin d => fn.2.2 (v k) (vw k))
  let ρ : Env ((rt_model_l (M := M) U ne)) d := ⟨fun k => ⟨values k, (rows k).1⟩, fun _ => ⟨u, hu⟩⟩
  let slot (k : Fin d) : Term (d + 1) := if v k = i then .newest else .bound k.succ
  have closedSlot (k : Fin d) : (slot k).freeSupport = [] := by simp [slot, apply_ite]
  refine ⟨d, φ.bind slot, ρ,
    (Definitional.Formula.freeClosed_bind_iff_of_closed slot closedSlot φ).mpr closed, fun x => ?_⟩
  obtain_dep ⟨g, upd, fn_g⟩ := senv_update_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z fn hi x.property
  refine (ssk_wit_decode_l ((kp_pair_l (ZF.modelsKP Z))) Z.1 hp params fill upd).trans
    ((satisfies_decode_l ((kp_pair_l (ZF.modelsKP Z))) Z.1 spec.1 code space).trans ?_)
  simp only [lp_expanded_satisfies_l, Definitional.Semantics.satisfies_bind]
  apply read g ((space g).mpr fn_g)
  intro k
  by_cases eq : v k = i
  · simp only [Definitional.Env.substitute, slot, ite_eq_left eq]
    exact (upd.2 _ _).mpr (Or.inl ⟨eq, rfl⟩)
  · simp only [Definitional.Env.substitute, slot, ite_eq_right eq]
    exact (upd.2 _ _).mpr (Or.inr ⟨eq, (rows k).2⟩)

/-- 传递载体上的任意有限扩展公式可在实际谓词关系图上读取。
    量词取遍同一载体，等号由原隶属的外延性解释。 -/
theoremₛ jpdef_expanded_read_l {c R : M.Domain}
    (tr : M.TransitiveSet U) (spec : Spred_d ((kp_pair_l (ZF.modelsKP Z))) c U T R)
    {d} (φ : LpExpandedFormula d) (ρ : Env ((rt_model_l (M := M) U ne)) d) :
    Formula.satisfies
      (⟨ρ.bound, ρ.free⟩ : Env (smdl_structure_l ((kp_pair_l (ZF.modelsKP Z))) (R := R) spec.1.2.1) d)
      (lp_expanded_to_diagonal_m φ) ↔ lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) ρ φ := by
  let B := lp_predicate_expansion_l ((rt_model_l (M := M) U ne)) ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T))
  let C := smdl_structure_l ((kp_pair_l (ZF.modelsKP Z))) (R := R) spec.1.2.1
  let e (x : B.Domain) : C.Domain := x
  have rel (x y : B.Domain) : B.mem x y ↔ C.mem (e x) (e y) := by
    change (M.mem x.val y.val ∨ x = y ∧ M.mem x.val T) ↔ M.PairMember ((kp_pair_l (ZF.modelsKP Z))) x.val y.val R
    have same : x.val = y.val ↔ x = y := ⟨Subtype.ext, congrArg Subtype.val⟩
    refine ((spec.2.2 x.val y.val).trans ?_).symm
    have decode : (M.mem x.val y.val ∨ x.val = y.val ∧ M.mem x.val T) ↔
        (M.mem x.val y.val ∨ x = y ∧ M.mem x.val T) :=
      or_congr Iff.rfl (and_congr same Iff.rfl)
    exact ⟨fun h => decode.mp h.2.2, fun h => ⟨x.property, y.property, decode.mpr h⟩⟩
  have asymm (x y : ((rt_model_l (M := M) U ne)).Domain) (h : ((rt_model_l (M := M) U ne)).mem x y) : ¬ ((rt_model_l (M := M) U ne)).mem y x :=
    lp_mem_asymm_l Z (x := x.val) (y := y.val) h
  have ext := rt_model_ext_l Z.1 tr ne
  have transport := formula_image_l (M := B) (N := C) e (fun x => ⟨x, rfl⟩) rel
    (lp_expanded_to_diagonal_m φ) (lp_expanded_diagonal_env_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) ρ)
  exact transport.symm.trans (lp_expanded_to_diagonal_sat_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) asymm ext φ ρ)

/-- 非空传递载体的内部谓词 Def 恰由带等号、隶属和谓词的有限公式及其有限参数刻画。
    从内部程序读回实际有限公式需要外部良基性。 -/
theoremₛ jpdef_mem_iff_expanded_l (wf : WellFounded M.mem) {ω D Y : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (mark : M.MemberSubset T U)
    (step : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D) :
    M.mem Y D ↔ ∃ (d : Nat) (φ : LpExpandedFormula (d + 1)) (ρ : Env ((rt_model_l (M := M) U ne)) d),
      φ.FreeClosed ∧ ∀ x : M.Domain, M.mem x Y ↔
        ∃ hx : M.mem x U, lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) (ρ.push ⟨x, hx⟩) φ := by
  classical
  obtain ⟨e, he⟩ := (show ∃ x, M.mem x U from ne.elim fun x => ⟨x.val, x.property⟩)
  have empty (none : ∀ x, ¬ M.mem x Y) :
      ∃ (d : Nat) (φ : LpExpandedFormula (d + 1)) (ρ : Env ((rt_model_l (M := M) U ne)) d),
        φ.FreeClosed ∧ ∀ x : M.Domain, M.mem x Y ↔
          ∃ hx : M.mem x U, lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) (ρ.push ⟨x, hx⟩) φ := by
    refine ⟨0, .falsum, ⟨Fin.elim0, fun _ => ⟨e, he⟩⟩, trivial, fun x =>
      ⟨fun hx => (none x hx).elim, ?_⟩⟩
    rintro ⟨_, hf⟩
    exact hf.elim
  constructor
  · intro hY
    obtain_dep ⟨sub, description⟩ := (step Y).mp hY
    rcases description with none | ⟨c, R, a, i, u, s, spec, code, hi, hu, cut⟩
    · exact empty none
    · by_cases assigned : ∃ p, M.mem p ω ∧ M.IsSetFunctionFromTo ((kp_pair_l (ZF.modelsKP Z))) s p U
      · obtain_dep ⟨p, hp, params⟩ := assigned
        obtain_dep ⟨n, F, r, valid⟩ := code
        obtain_dep ⟨d, φ, ρ, closed, truth⟩ :=
          jpdef_witness_formula_l Z ne wf hw spec valid hi hu hp params
        refine ⟨d, φ, ρ, closed, fun x => ⟨fun hx => ?_, fun ⟨hx, test⟩ => ?_⟩⟩
        · exact ⟨sub x hx, (truth ⟨x, sub x hx⟩).mp ((cut x (sub x hx)).mp hx)⟩
        · exact (cut x hx).mpr ((truth ⟨x, hx⟩).mpr test)
      · apply empty
        intro x hx
        obtain_dep ⟨p, _, _, hp, params, _, _, _⟩ := (cut x (sub x hx)).mp hx
        exact assigned ⟨p, hp, params⟩
  · rintro ⟨d, φ, ρ, closed, cut⟩
    obtain_dep ⟨c, R, spec⟩ := spred_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z ⟨e, he⟩ mark
    let C := smdl_structure_l ((kp_pair_l (ZF.modelsKP Z))) (R := R) spec.1.2.1
    let η : Env C d := ⟨ρ.bound, ρ.free⟩
    let g := lp_expanded_to_diagonal_m φ
    have cg : g.FreeClosed := lp_expanded_to_diagonal_closed_l φ closed
    let ψ : UnarySchema d := ⟨closedₛ[cg] g⟩
    have read (x : C.Domain) : ψ.denote η x ↔ lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) (ρ.push x) φ :=
      (UnarySchema.read_open g cg η x).trans (jpdef_expanded_read_l Z ne tr spec φ (ρ.push x))
    exact jpdef_formula_mem_l Z hw tr step spec ψ η (fun x =>
      (cut x).trans (exists_congr fun hx => (read ⟨x, hx⟩).symm))

end Nonempty

/-- 空载体的 Def 后继是其单点集。 -/
theoremₛ jpdef_empty_carrier_l {ω U T D Y : M.Domain}
    (empty : ∀ x, ¬ M.mem x U) (step : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D) :
    M.mem Y D ↔ Y = U := by
  constructor
  · intro mem
    have sub := ((step Y).mp mem).1
    exact Z.1.eq_of_same_members Y U
      (fun x => ⟨sub x, fun hx => (empty x hx).elim⟩)
  · intro eq
    subst Y
    exact (step U).mpr ⟨fun _ h => h, Or.inl empty⟩

end YesMetaZFC.SetTheory.InnerModel
