import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintTermFormula
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import YesMetaZFC.SetTheory.InnerModel.Order.Statement

/-! # 原 Jensen 层中的标准 Skolem 见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private def jh_output_slot_l {n : Nat} : Fin (n+1) → Fin (n+1) :=
  Fin.cases (Fin.last n) (fun i => i.castSucc)

private def jh_candidate_slot_l {n : Nat} : Fin (n+1) → Fin (n+2) :=
  Fin.cases 0 (fun i => i.castSucc.succ)

/-- 前 n 槽保留输入。末槽是输出，绑定的候选变量用来排除较早见证。 -/
private noncomputable def jh_least_witness_body_m {n : Nat} (φ : Formula 0 (n+1)) :
    Formula 1 (n+1) :=
  .conj ((pure_raise_m φ).rename jh_output_slot_l)
    (.forallE (.imp ((pure_raise_m φ).rename jh_candidate_slot_l)
      (.neg (gw_pred_m js_less_s.schema .newest (.bound (Fin.last n).succ)))))

private noncomputable def jh_least_witness_m {n : Nat} (φ : Formula 0 (n+1)) :
    Formula 0 (n+1) :=
  source_core_l (jh_least_witness_body_m φ)

private theoremₛ jh_least_witness_closed_l {n : Nat} (φ : Formula 0 (n+1)) (hc : φ.FreeClosed) :
    (jh_least_witness_m φ).FreeClosed := by
  have raised := pure_raise_closed_l φ hc
  have output := (Definitional.Formula.freeClosed_rename jh_output_slot_l _).mpr raised
  have candidate := (Definitional.Formula.freeClosed_rename jh_candidate_slot_l _).mpr raised
  have order : (gw_pred_m js_less_s.schema (.newest : Term (n+2))
      (.bound (Fin.last n).succ)).FreeClosed := by
    simp -implicitDefEqProofs
  exact source_core_closed_l (jh_least_witness_body_m φ) ⟨output, candidate, order⟩

private theoremₛ jh_least_witness_sat_l {N : Structure.{u}} {n : Nat}
    (φ : Formula 0 (n+1)) (hc : φ.FreeClosed) (ρ : Env N n) (x : N.Domain) :
    St_pred_d (N := N) (jh_least_witness_m φ) ρ.free ρ.bound x ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push x) φ ∧ ∀ y, (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push y) φ →
        ¬ js_less_s.schema.denote (⟨Fin.elim0, ρ.free⟩ : Env N 0) y x := by
  let η : Env N (n+1) := St_env_m (N := N) ρ.free ρ.bound x
  let ζ : Env N 0 := ⟨Fin.elim0, ρ.free⟩
  have output : (η.reindex jh_output_slot_l).bound = (ρ.push x).bound := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Fin.lastCases x ρ.bound (Fin.last n) = x
      simp only [Fin.lastCases_last]
    · change Fin.lastCases x ρ.bound j.castSucc = ρ.bound j
      simp only [Fin.lastCases_castSucc]
  have candidate (y : N.Domain) :
      ((η.push y).reindex jh_candidate_slot_l).bound = (ρ.push y).bound := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change Fin.lastCases x ρ.bound j.castSucc = ρ.bound j
    simp only [Fin.lastCases_castSucc]
  have readOutput : Formula.satisfies η ((pure_raise_m φ).rename jh_output_slot_l) ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push x) φ :=
    (Formula.satisfies_rename η jh_output_slot_l _).trans
      ((Formula.closed_env_l _ (pure_raise_closed_l φ hc) output).trans (pure_raise_sat_l φ _))
  have readCandidate (y : N.Domain) :
      Formula.satisfies (η.push y) ((pure_raise_m φ).rename jh_candidate_slot_l) ↔
        (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push y) φ :=
    (Formula.satisfies_rename (η.push y) jh_candidate_slot_l _).trans
      ((Formula.closed_env_l _ (pure_raise_closed_l φ hc) (candidate y)).trans (pure_raise_sat_l φ _))
  have compare (y : N.Domain) :
      Formula.satisfies (η.push y) (gw_pred_m js_less_s.schema .newest (.bound (Fin.last n).succ)) ↔
        js_less_s.schema.denote ζ y x := by
    have out : ((.bound (Fin.last n).succ : Term (n+2)).eval (η.push y)) = x := by
      change Fin.lastCases x ρ.bound (Fin.last n) = x
      simp only [Fin.lastCases_last]
    rw [gw_pred_sat_l js_less_s.schema ζ, out] <;> rfl
  change (Definitional.Semantics.satisfies Semantics.interpretation) η (source_core_l (jh_least_witness_body_m φ)) ↔ _
  refine (source_core_sat_l (jh_least_witness_body_m φ) η).trans ?_
  change Formula.satisfies η (jh_least_witness_body_m φ) ↔
    (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push x) φ ∧ ∀ y, (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push y) φ → ¬ js_less_s.schema.denote ζ y x
  simp only [jh_least_witness_body_m, Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_neg_iff, readOutput, readCandidate, compare]

variable (Z : M.Models ZF)

include Z in
/-- 在背景中分离整个见证集。相对化只在这个分离公式中使用层集参数。 -/
private theoremₛ jh_witness_set_l {X : M.Domain} (tr : M.TransitiveSet X)
    (hn : Nonempty {x : M.Domain // M.mem x X}) {n : Nat}
    (φ : Formula 0 (n+1)) (hc : φ.FreeClosed) (ρ : Env (rt_model_l X hn) n) :
    ∃ Y, M.MemberSubset Y X ∧
      ∀ x : (rt_model_l X hn).Domain, M.mem x.val Y ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push x) φ := by
  let η := (image_env_l (M := rt_model_l X hn) (N := M) Subtype.val ρ).push X
  let coords : Fin (n+1) → Term (n+2) := Fin.cases .newest (fun i => .bound i.succ.succ)
  let rel := lr_rel_m (pure_raise_m φ) (.bound 1) coords
  have closed : rel.FreeClosed :=
    lr_rel_closed_l (pure_raise_m φ) (pure_raise_closed_l φ hc) (.bound 1) coords rfl
      (Fin.cases rfl (fun _ => rfl))
  let pred : UnarySchema (n+1) := ⟨Definitional.ClosedFormula.of_open rel closed⟩
  obtain_dep ⟨Y, read⟩ := ZF.separation_exists_d Z pred η X
  refine ⟨Y, fun t ht => ((read t).mp ht).1, fun x => ?_⟩
  have truth : pred.denote η x.val ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push x) φ :=
    (UnarySchema.read_open rel closed η x.val).trans
      ((sc_relative_sat_l tr hn (pure_raise_m φ) (pure_raise_closed_l φ hc) (ρ.push x)
        (η.push x.val) (.bound 1) coords rfl (Fin.cases rfl (fun _ => rfl))).trans
        (pure_raise_sat_l φ (ρ.push x)))
  exact (read x.val).trans ⟨fun h => truth.mp h.2, fun h => ⟨x.property, truth.mpr h⟩⟩

include Z in
/-- 每个实际非空 Jensen 层都有纯公式定义的 Skolem 见证。 -/
theoremₛ jh_bl_witness_l {a X : M.Domain} (ha : M.IsOrdinal a) (layer : Jh_value_d a X)
    (hn : Nonempty {x : M.Domain // M.mem x X}) : Bl_witness_d (rt_model_l X hn) := by
  let hK := ZF.models_kpi_l Z
  have tr := jh_value_transitive_l hK layer
  intro n φ hc
  refine ⟨jh_least_witness_m φ, jh_least_witness_closed_l φ hc, ?_⟩
  rintro ρ ⟨x₀, hx₀⟩
  let ζ : Env (rt_model_l X hn) 0 := ⟨Fin.elim0, ρ.free⟩
  have order : Gw_order_d (js_less_s.schema.denote ζ) :=
    (gw_sentence_sat_l (rt_model_ext_l Z.1 tr hn) js_less_s.schema ζ).mp
      ((Structure.satisfiesSentence_iff _ js_universe_s).mp (jh_order_model_l hK ha layer hn) ρ.free)
  obtain_dep ⟨Y, inside, read⟩ := jh_witness_set_l Z tr hn φ hc ρ
  have constructible (t : M.Domain) (ht : M.mem t Y) : L_d t :=
    ⟨a, X, ⟨ha, layer⟩, inside t ht⟩
  obtain_dep ⟨m, hm, least⟩ := js_min_l hK constructible ⟨x₀.val, (read x₀).mpr hx₀⟩
  let x : (rt_model_l X hn).Domain := ⟨m, inside m hm⟩
  have hx : (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push x) φ := (read x).mp hm
  have before (y : (rt_model_l X hn).Domain) (hy : (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push y) φ) :
      x = y ∨ js_less_s.schema.denote ζ x y :=
    (least y.val ((read y).mpr hy)).elim (fun eq => Or.inl (Subtype.ext eq))
      (fun lt => Or.inr ((jh_local_sigma1_l hK ha layer hn ζ x y).mpr lt))
  have pred : St_pred_d (N := rt_model_l X hn) (jh_least_witness_m φ) ρ.free ρ.bound x := by
    apply (jh_least_witness_sat_l φ hc ρ x).mpr
    refine ⟨hx, fun y hy hyx => ?_⟩
    rcases before y hy with eq | hxy
    · subst y
      exact order.1 x hyx
    · exact order.1 x (order.2.1 x y x hxy hyx)
  refine ⟨x, ⟨pred, fun y hy => ?_⟩, hx⟩
  have truth := (jh_least_witness_sat_l φ hc ρ y).mp hy
  exact (before y truth.1).elim (fun eq => eq.symm) (fun hxy => (truth.2 x hx hxy).elim)

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theoremₛ jh_smem_pure_l {c X R : M.Domain} (src : Smem_d I c X R)
    (hn : Nonempty {x : M.Domain // M.mem x X}) {n : Nat} (φ : Formula 0 n)
    (ρ : Env (rt_model_l X hn) n) :
    (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨ρ.bound, ρ.free⟩ : Env (smdl_structure_l I (R := R) src.1.2.1) n) φ :=
  (pure_raise_sat_l φ ρ).symm.trans
    ((smem_formula_l I src hn (pure_raise_m φ) ρ).trans (pure_raise_sat_l φ _))

include Z in
/-- 把原层的见证公式用于同一层的实际成员关系编码。 -/
theoremₛ jh_smem_bl_witness_l {a c X R : M.Domain} (ha : M.IsOrdinal a) (layer : Jh_value_d a X)
    (src : Smem_d I c X R) : Bl_witness_d (smdl_structure_l I (R := R) src.1.2.1) := by
  let hn : Nonempty {x : M.Domain // M.mem x X} := src.1.2.1.elim (fun t ht => ⟨⟨t, ht⟩⟩)
  let N := smdl_structure_l I (R := R) src.1.2.1
  let P := rt_model_l X hn
  have witness : Bl_witness_d P := jh_bl_witness_l Z ha layer hn
  intro n φ hc
  obtain_dep ⟨ψ, closed, select⟩ := witness φ hc
  refine ⟨ψ, closed, fun ρ yes => ?_⟩
  let η : Env P n := ⟨ρ.bound, ρ.free⟩
  have body (y : N.Domain) : (Definitional.Semantics.satisfies Semantics.interpretation) (η.push y) φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push y) φ :=
    jh_smem_pure_l I src hn φ (η.push y)
  have label (y : N.Domain) :
      St_pred_d (N := P) ψ η.free η.bound y ↔ St_pred_d (N := N) ψ ρ.free ρ.bound y :=
    jh_smem_pure_l I src hn ψ (St_env_m η.free η.bound y)
  obtain_dep ⟨x, hx, hφ⟩ := select η (yes.imp (fun y hy => (body y).mpr hy))
  exact ⟨x, ⟨(label x).mp hx.1, fun y hy => hx.2 y ((label y).mpr hy)⟩, (body x).mp hφ⟩

end YesMetaZFC.SetTheory.InnerModel
