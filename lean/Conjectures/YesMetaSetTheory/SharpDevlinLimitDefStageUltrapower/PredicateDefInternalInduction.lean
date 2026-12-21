import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefValueSyntax
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefClosure
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # 带谓词 Def 层的内部成员归纳

用内部对象语言描述层值与所需性质，以背景 ZF 的成员归纳证明传递性和秩界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

/-- 实际 Def 层的传递性。归纳使用背景模型中的实际公式。 -/
theoremₛ jpdef_value_trans_induction_l {ω a U : M.Domain}
    (hw : M.IsOmega ω) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) :
    M.TransitiveSet U := by
  let slots (i : Fin n) : Term (n + 3) := .bound i.succ.succ.succ
  let value : Formula 1 (n + 3) :=
    jpdef_value_m (𝒞 := kpair_convention_l) P slots (.bound 2) (.bound 1) .newest
  let transitive : Formula 1 (n + 3) :=
    .forallE (.imp (.mem .newest (.bound 1))
      (.forallE (.imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))))
  have cv : value.FreeClosed :=
    jpdef_value_m_freeClosed P slots _ _ _ (fun _ => rfl) rfl rfl rfl
  have ct : transitive.FreeClosed :=
    ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  let body : Formula 1 (n + 2) := .forallE (.imp value transitive)
  have closed : body.FreeClosed := ⟨cv, ct⟩
  let φ : UnarySchema (n + 1) := ⟨closedₛ[closed] body⟩
  let η := ρ.push ω
  have read (b : M.Domain) : φ.denote η b ↔
      ∀ V, Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b V → M.TransitiveSet V := by
    refine (UnarySchema.read_open body closed η b).trans ?_
    simp only [body, value, transitive, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      jpdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1] <;> rfl
  have step (b : M.Domain) (ih : ∀ c, M.mem c b → φ.denote η c) :
      φ.denote η b := by
    apply (read b).mpr
    intro V hV x hx y hy
    obtain ⟨c, hc, S, T, hS, next, xt⟩ := (jpdef_value_equation_l Z P ρ hV x).mp hx
    have trS := (read c).mp (ih c hc) S hS
    obtain_dep ⟨A, trace, defStep⟩ := next
    have marked : M.MemberSubset A S := fun t ht => ((trace t).mp ht).1
    have trT := (jpdef_transitive_l Z hw trS marked defStep).2.1
    exact (jpdef_value_equation_l Z P ρ hV y).mpr
      ⟨c, hc, S, T, hS, ⟨A, trace, defStep⟩, trT x xt y hy⟩
  exact (read a).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ η step a) U hU

variable (k : M.Models KP) in
private set_predicate Jpdef_rank_imp_d / jpdef_rank_imp_m (a U V) in M
    using k, k.1, (kp_pair_l k) :=
  ⟪V_d(a, V) → U ⊆ V⟫

/-- 同一序数处的实际 Def 层包含于背景累积层。 -/
theoremₛ jpdef_value_rank_subset_zf_l {ω a U V : M.Domain}
    (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U) (hV : V_d ((kp_pair_l (ZF.modelsKP Z))) a V) :
    M.MemberSubset U V := by
  let slots (i : Fin n) : Term (n + 4) := .bound i.succ.succ.succ.succ
  let value : Formula 1 (n + 4) :=
    jpdef_value_m (𝒞 := kpair_convention_l) P slots (.bound 3) (.bound 2) (.bound 1)
  let bound : Formula 1 (n + 4) := jpdef_rank_imp_m (.bound 2) (.bound 1) .newest
  have cv : value.FreeClosed :=
    jpdef_value_m_freeClosed P slots _ _ _ (fun _ => rfl) rfl rfl rfl
  have cb : bound.FreeClosed := jpdef_rank_imp_m_freeClosed _ _ _ rfl rfl rfl
  let body : Formula 1 (n + 2) := .forallE (.forallE (.imp value bound))
  have closed : body.FreeClosed := ⟨cv, cb⟩
  let φ : UnarySchema (n + 1) := ⟨closedₛ[closed] body⟩
  let η := ρ.push ω
  have read (b : M.Domain) : φ.denote η b ↔
      ∀ X W, Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b X → V_d ((kp_pair_l (ZF.modelsKP Z))) b W → M.MemberSubset X W := by
    refine (UnarySchema.read_open body closed η b).trans ?_
    simp only [body, value, bound, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, jpdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1,
      jpdef_rank_imp_sat_l (ZF.modelsKP Z)] <;> rfl
  have step (b : M.Domain) (ih : ∀ c, M.mem c b → φ.denote η c) :
      φ.denote η b := by
    apply (read b).mpr
    intro X W hX hW x hx
    obtain ⟨c, hc, S, T, hS, next, xt⟩ := (jpdef_value_equation_l Z P ρ hX x).mp hx
    obtain ⟨R, hR⟩ := ZF.v_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z ((v_ordinal_l ((kp_pair_l (ZF.modelsKP Z))) hW).mem hc)
    obtain_dep ⟨A, _, hStep⟩ := next
    have sub : M.MemberSubset x S := ((hStep x).mp xt).1
    have prior : M.MemberSubset S R := (read c).mp (ih c hc) S R hS hR
    exact (ZF.v_unfold_l ((kp_pair_l (ZF.modelsKP Z))) Z hW x).mpr ⟨c, R, hc, hR, fun y hy => prior y (sub y hy)⟩
  exact (read a).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ η step a) U V hU hV

/-- 原载体及其实际谓词迹都属于紧邻的 Def 后继。 -/
theoremₛ jpdef_successor_trace_zf_l {ω a b U V : M.Domain}
    (hw : M.IsOmega ω) (hs : M.SuccessorOf b a)
    (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U)
    (hV : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b V) :
    M.mem U V ∧ ∃ T, M.mem T V ∧
      ∀ x, M.mem x T ↔ M.mem x U ∧ P.denote ρ x := by
  obtain ⟨W, next⟩ := jpdef_next_exists_l Z P ρ ω U
  obtain_dep ⟨T, trace, step⟩ := next
  have tr := jpdef_value_trans_induction_l Z P ρ hw hU
  have sub : M.MemberSubset T U := fun x hx => ((trace x).mp hx).1
  have closure := jpdef_transitive_l Z hw tr sub step
  have lift (x : M.Domain) (hx : M.mem x W) : M.mem x V :=
    (jpdef_value_equation_l Z P ρ hV x).mpr
      ⟨a, hs.predecessor_mem, U, W, hU, ⟨T, trace, step⟩, hx⟩
  exact ⟨lift U closure.2.2.1, T, lift T closure.2.2.2, trace⟩

end YesMetaZFC.SetTheory.InnerModel
