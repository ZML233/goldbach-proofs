import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.DefSuccessor
import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax
import YesMetaZFC.SetTheory.InnerModel.Separation.Definable

/-! # Def 后继与相对 Jensen 后继的比较 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

private theoremₛ jdef_code_schema_l (wf : WellFounded M.mem)
    {ω U c R a n F r i u s p : M.Domain} (hw : M.IsOmega ω) (tr : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c U R) (code : Sformula_d (kp_pair_l (ZF.modelsKP hZF)) ω a n F r) (hi : M.mem i ω) (hu : M.mem u U)
    (hp : M.mem p ω) (params : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) s p U)
    (hn : Nonempty {x : M.Domain // M.mem x U}) :
    ∃ (d : Nat) (φ : UnarySchema d) (ρ : Env (rt_model_l U hn) d),
      ∀ x : (rt_model_l U hn).Domain, Ssk_wit_d (kp_pair_l (ZF.modelsKP hZF)) ω c U u a i s x.val ↔ φ.denote ρ x := by
  classical
  obtain_dep ⟨d, v, φ, _, vw, closed, read⟩ := sfm_decompile_l hZF wf hw code.2.1 code.2.2
  obtain_dep ⟨E, space, _⟩ := senv_space_l (kp_pair_l (ZF.modelsKP hZF)) hZF ω src.1.2.1
  obtain_dep ⟨f, fill, fn⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP hZF)) hZF params hu
  obtain_dep ⟨values, rows⟩ := Classical.axiomOfChoice (fun k : Fin d => fn.2.2 (v k) (vw k))
  let N := rt_model_l U hn
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) src.1.2.1
  let ρ : Env N d := ⟨fun k => ⟨values k, (rows k).1⟩, fun _ => ⟨u, hu⟩⟩
  let η : Env L d := ⟨ρ.bound, ρ.free⟩
  let e (k : Fin d) : Term (d + 1) := if v k = i then .newest else .bound k.succ
  have ce (k : Fin d) : (e k).freeSupport = [] := by
    change (if v k = i then Term.newest else Term.bound k.succ : Term (d + 1)).freeSupport = []
    by_cases eq : v k = i
    · rw [ite_eq_left eq]
      rfl
    · rw [ite_eq_right eq]
      rfl
  have closedBind : (φ.bind e).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed e ce φ).mpr closed
  let ψ : UnarySchema d := {
    code := closedₛ[closedBind] φ.bind e }
  have ext := rf_ext_mem_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1 tr src
  refine ⟨d, ψ, ρ, fun x => ?_⟩
  obtain_dep ⟨g, update, fn_g⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP hZF)) hZF fn hi x.property
  have test : Ssat_d (kp_pair_l (ZF.modelsKP hZF)) U R E F n r g ↔ ψ.denote η x := by
    refine Iff.trans ?_ (UnarySchema.read_open (φ.bind e) closedBind η x).symm
    rw [Formula.satisfies_bind]
    apply read U R E c g src.1 ext space ((space g).mpr fn_g)
    intro k
    by_cases eq : v k = i
    · simp only [Definitional.Env.substitute, e, ite_eq_left eq]
      exact (update.2 _ _).mpr (Or.inl ⟨eq, rfl⟩)
    · simp only [Definitional.Env.substitute, e, ite_eq_right eq]
      exact (update.2 _ _).mpr (Or.inr ⟨eq, (rows k).2⟩)
  have native : ψ.denote η x ↔ ψ.denote ρ x :=
    (UnarySchema.denote_iff ψ η x).trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP hZF)) src hn ψ.code.erase (ρ.push x)).symm.trans (UnarySchema.denote_iff ψ ρ x).symm)
  exact (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1 hp params fill update).trans
    ((satisfies_decode_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1 src.1 code space).trans (test.trans native))

/-- 外部良基背景中，统一内部 Def 成员关系等价于实际有限原公式与有限参数的定义性。 -/
theoremₛ jdef_mem_iff_formula_l (wf : WellFounded M.mem) {ω U D Y : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (hD : Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U D)
    (hn : Nonempty {x : M.Domain // M.mem x U}) : M.mem Y D ↔
    ∃ (d : Nat) (φ : UnarySchema d) (ρ : Env (rt_model_l U hn) d),
      ∀ x : M.Domain, M.mem x Y ↔ ∃ hx : M.mem x U, φ.denote ρ ⟨x, hx⟩ := by
  classical
  have empty (hY : ∀ x, ¬ M.mem x Y) :
      ∃ (d : Nat) (φ : UnarySchema d) (ρ : Env (rt_model_l U hn) d),
        ∀ x : M.Domain, M.mem x Y ↔ ∃ hx : M.mem x U, φ.denote ρ ⟨x, hx⟩ := by
    let φ : UnarySchema 0 := { code := closedₛ .falsum }
    let ρ : Env (rt_model_l U hn) 0 := ⟨Fin.elim0, fun _ => Classical.choice hn⟩
    refine ⟨0, φ, ρ, fun x => ⟨fun hx => (hY x hx).elim, ?_⟩⟩
    rintro ⟨hx, hv⟩
    have hf := (UnarySchema.read_open .falsum (by trivial) ρ ⟨x, hx⟩).mp hv
    exact False.elim ((Formula.satisfies_falsum_iff _).mp hf)
  constructor
  · intro mem
    obtain_dep ⟨sub, hY⟩ := (hD Y).mp mem
    rcases hY with hY | ⟨c, R, a, i, u, s, src, hc, hi, hu, read⟩
    · exact empty hY
    · by_cases assigned : ∃ p, M.mem p ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) s p U
      · obtain_dep ⟨p, hp, params⟩ := assigned
        obtain_dep ⟨n, F, r, code⟩ := hc
        obtain_dep ⟨d, φ, ρ, test⟩ := jdef_code_schema_l hZF wf hw tr src code hi hu hp params hn
        refine ⟨d, φ, ρ, fun x => ⟨fun hx => ?_, fun ⟨hx, hv⟩ => ?_⟩⟩
        · exact ⟨sub x hx, (test ⟨x, sub x hx⟩).mp ((read x (sub x hx)).mp hx)⟩
        · exact (read x hx).mpr ((test ⟨x, hx⟩).mpr hv)
      · apply empty
        intro x hx
        obtain_dep ⟨p, f, g, hp, hs, _, _, _⟩ := (read x (sub x hx)).mp hx
        exact assigned ⟨p, hp, hs⟩
  · rintro ⟨_, φ, ρ, hY⟩
    exact jdef_formula_mem_l hZF hw tr hD hn φ ρ hY

/-- 包含传递载体及其成员的 rud 闭包同时包含全部 Def 子集。 -/
theoremₛ jdef_subset_rud_l (wf : WellFounded M.mem) {ω U D C : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (hD : Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U D)
    (closed : Rd_closed_d C) (hUC : M.mem U C) (sub : M.MemberSubset U C) : M.MemberSubset D C := by
  classical
  intro Y hY
  by_cases ne : Nonempty {x : M.Domain // M.mem x U}
  · obtain_dep ⟨d, φ, ρ, spec⟩ := (jdef_mem_iff_formula_l hZF wf hw tr hD ne).mp hY
    obtain_dep ⟨X, hxC, hx⟩ := rt_definable_l (ZF.modelsKP hZF) closed hUC sub tr ne φ ρ
    exact hZF.1.eq_of_same_members X Y (fun x => (hx x).trans (spec x).symm) ▸ hxC
  · have empty x (hx : M.mem x U) : False := ne ⟨⟨x, hx⟩⟩
    exact ((jdef_empty_l hZF hD empty Y).mp hY).symm ▸ hUC

/-- 每个相对 Jensen 层的全部 Def 子集共同落在序数后继所索引的相对层。 -/
theoremₛ ja_def_step_subset_succ_l (wf : WellFounded M.mem) {ω S a U D : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet S) (hU : Ja_d S a U) (hD : Jdef_step_d (kp_pair_l (ZF.modelsKP hZF)) ω U D) :
    ∃ b C, M.SuccessorOf b a ∧ Ja_d S b C ∧ M.MemberSubset D C := by
  let K := ZF.models_kpi_l hZF
  obtain_dep ⟨b, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP hZF) hU.1
  obtain_dep ⟨C, hC⟩ := ja_value_exists_l S K b
  have step := jh_step_spec_l K (ja_successor_l S K hU.1 succ hU.2 hC)
  exact ⟨b, C, succ, ⟨ob, hC⟩,
    jdef_subset_rud_l hZF wf hw (ja_transitive_l S K tr hU.2) hD step.1 step.2.2 step.2.1⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
