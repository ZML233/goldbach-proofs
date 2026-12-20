import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.DefComparison
import YesMetaZFC.SetTheory.InnerModel.Separation.Enclosure

/-! # 传递基集的两种 Jensen 起层 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 当 `X` 自身传递时，包含 `X` 的最小传递集合精确为 `X ∪ {X}`。 -/
theoremₛ tc_eq_adjoin_transitive_l (k : M.Models KP) {X S : M.Domain}
    (tr : M.TransitiveSet X) (tc : Tc_d X S) : M.SuccessorOf S X := by
  obtainₛ T, read := ⟪X ∪ {X}⟫
  have closed : M.TransitiveSet T := by
    intro a ha y hy
    exact (read y).mpr (Or.inl (((read a).mp ha).elim (fun h => tr a h y hy) (fun e => e ▸ hy)))
  have least : Tc_d X T :=
    ⟨closed, (read X).mpr (Or.inr rfl), fun A hA hX y hy =>
      ((read y).mp hy).elim (hA X hX y) (fun e => e.symm ▸ hX)⟩
  have eq := tc_unique_l k.1 tc least
  intro y
  rw [eq]
  exact (read y).trans (or_congr_right ⟨fun e => e ▸ (fun _ => Iff.rfl), k.1.eq_of_same_members y X⟩)

/-- `X ∪ {X}` 已经是从 `X` 计算的第一个 rud 闭包的元素，两种后继共同满足最小性。 -/
private theoremₛ jh_step_adjoin_seed_l (K : M.Models KPi) {X S C : M.Domain}
    (hS : M.SuccessorOf S X) : Jh_step_d X C ↔ Jh_step_d S C := by
  let k := (KPi.models_iff_l.mp K).1
  have forward {W : M.Domain} (hW : Jh_step_d X W) : Jh_step_d S W := by
    obtain_dep ⟨U, hU, w⟩ := hW
    have eq := Structure.SuccessorOf.eq k.1 hU hS
    subst U
    obtain ⟨D, hD⟩ := jh_step_exists_l K S
    obtain_dep ⟨T, hT, d⟩ := hD
    have hw := rd_closure_spec_l K w
    have hd := rd_closure_spec_l K d
    have hXW : M.mem X W := hw.2.1 X hS.predecessor_mem
    obtain_dep ⟨P, hp, put⟩ := rd_insert_closed_l k hw.1 hXW hXW
    have eq : P = S := k.1.eq_of_same_members P S fun y =>
      (put y).trans ((or_congr_right
        ⟨fun e => e ▸ (fun _ => Iff.rfl), k.1.eq_of_same_members y X⟩).trans (hS y).symm)
    have hSW : M.mem S W := eq ▸ hp
    have wd := hw.2.2 D hd.1 (fun y hy => hd.2.1 y ((hT y).mpr (Or.inl hy)))
    have dw := hd.2.2 W hw.1 (fun y hy => ((hT y).mp hy).elim (hw.2.1 y)
      (fun e => (k.1.eq_of_same_members y S e).symm ▸ hSW))
    have e := k.1.eq_of_same_members D W (fun y => ⟨dw y, wd y⟩)
    exact ⟨T, hT, e ▸ d⟩
  refine ⟨forward, fun hC => ?_⟩
  obtain ⟨W, hW⟩ := jh_step_exists_l K X
  exact jh_step_unique_l K (forward hW) hC ▸ hW

/-- 从 `X` 或 `X ∪ {X}` 起步，同一个正内部序数给出同一相对 Jensen 层。 -/
theoremₛ ja_adjoin_seed_eq_l (K : M.Models KPi) {X S a U V : M.Domain}
    (hs : M.SuccessorOf S X) (oa : M.IsOrdinal a) (ne : ∃ x, M.mem x a)
    (hu : Ja_value_d X a U) (hv : Ja_value_d S a V) : U = V := by
  obtain ⟨k, ind⟩ := KPi.models_iff_l.mp K
  obtain ⟨z, hz⟩ := KP.exists_empty k
  have oz := Structure.IsOrdinal.of_no_members hz
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => S), fun _ => X⟩
  let φ : UnarySchema 2 := { code := closedₛ (.imp (KP.ord0_m .newest)
    (.imp (Formula.existsMem .newest .truth) (.forallE (.forallE
      (.imp (ja_value_m (.bound 3) (.bound 2) (.bound 1))
        (.imp (ja_value_m (.bound 4) (.bound 2) .newest) (Formula.extensionalEq (.bound 1) .newest))))))) }
  have read b : φ.denote ρ b ↔ (M.IsOrdinal b → (∃ x, M.mem x b) →
      ∀ A B, Ja_value_d X b A → Ja_value_d S b B → A = B) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, KP.ord0_sat_l k, Formula.satisfies_existsMem_iff,
      Formula.satisfies_truth_iff, and_true, Formula.satisfies_forall_iff, ja_value_sat_l,
      Formula.satisfies_extensionalEq_iff_eq k.1, Definitional.Term.eval_newest] <;> rfl
  apply (read a).mp (ind φ ρ ?_ a) oa ne U V hu hv
  intro b ih
  apply (read b).mpr
  intro ob nonempty A B hA hB
  have zb := ob.empty_mem_of_nonempty k nonempty hz
  obtain ⟨A₀, hA₀⟩ := ja_value_exists_l X K z
  obtain ⟨W, hW⟩ := jh_step_exists_l K X
  have hWA : Jh_step_d A₀ W := (ja_zero_l X K hz hA₀).symm ▸ hW
  have hSB : M.MemberSubset S B := ja_seed_l S K hB
  have hXB : M.MemberSubset X B := fun y hy => hSB y ((hs y).mpr (Or.inl hy))
  have hSA : M.MemberSubset S A := fun y hy =>
    (ja_equation_l X K hA y).mpr (Or.inr ⟨z, zb, A₀, hA₀, W, hWA,
      (jh_step_spec_l K ((jh_step_adjoin_seed_l K hs).mp hW)).2.1 y hy⟩)
  have step (c : M.Domain) (hc : M.mem c b) {P Q R : M.Domain}
      (hp : Ja_value_d X c P) (hq : Ja_value_d S c Q) : Jh_step_d P R ↔ Jh_step_d Q R := by
    rcases KP.ordinal_trichotomy_l k oz (ob.mem hc) with e | zc | cz
    · subst c
      have ep := ja_zero_l X K hz hp
      have eq := ja_zero_l S K hz hq
      rw [ep, eq]
      exact jh_step_adjoin_seed_l K hs
    · rw [(read c).mp (ih c hc) (ob.mem hc) ⟨z, zc⟩ P Q hp hq]
    · exact (hz c cz).elim
  apply k.1.eq_of_same_members A B
  intro y
  rw [ja_equation_l X K hA y, ja_equation_l S K hB y]
  constructor
  · rintro (hy | ⟨c, hc, P, hp, R, hr, hy⟩)
    · exact (ja_equation_l S K hB y).mp (hXB y hy)
    · obtain ⟨Q, hq⟩ := ja_value_exists_l S K c
      exact Or.inr ⟨c, hc, Q, hq, R, (step c hc hp hq).mp hr, hy⟩
  · rintro (hy | ⟨c, hc, Q, hq, R, hr, hy⟩)
    · exact (ja_equation_l X K hA y).mp (hSA y hy)
    · obtain ⟨P, hp⟩ := ja_value_exists_l X K c
      exact Or.inr ⟨c, hc, P, hp, R, (step c hc hp hq).mpr hr, hy⟩

/-- 第零层可能不同，取并后 `X` 和它的单点传递闭包生成同一个内模型。 -/
theoremₛ la_tc_eq_of_transitive_l (K : M.Models KPi) {X S x : M.Domain}
    (tr : M.TransitiveSet X) (tc : Tc_d X S) : La_d X x ↔ La_d S x := by
  let k := (KPi.models_iff_l.mp K).1
  have hs := tc_eq_adjoin_transitive_l k tr tc
  constructor
  · rintro ⟨a, A, ⟨oa, ha⟩, hx⟩
    obtain_dep ⟨b, ob, hb⟩ := KP.ordinal_successor_l k oa
    obtain ⟨B, hB⟩ := ja_value_exists_l X K b
    obtain ⟨C, hC⟩ := ja_value_exists_l S K b
    have eq := ja_adjoin_seed_eq_l K hs ob ⟨a, hb.predecessor_mem⟩ hB hC
    exact ⟨b, C, ⟨ob, hC⟩, eq ▸ ja_mono_l X K (ob.transitive a hb.predecessor_mem) ha hB x hx⟩
  · rintro ⟨a, A, ⟨oa, ha⟩, hx⟩
    obtain_dep ⟨b, ob, hb⟩ := KP.ordinal_successor_l k oa
    obtain ⟨B, hB⟩ := ja_value_exists_l X K b
    obtain ⟨C, hC⟩ := ja_value_exists_l S K b
    have eq := ja_adjoin_seed_eq_l K hs ob ⟨a, hb.predecessor_mem⟩ hB hC
    exact ⟨b, B, ⟨ob, hB⟩, eq.symm ▸ ja_mono_l S K (ob.transitive a hb.predecessor_mem) ha hC x hx⟩

/-- For transitive `X`, `TC({X}) ⊆ Def(X) ⊆ J₁(TC({X}))`. The right-hand
bound uses external well-foundedness to decode all internal Def formulas. -/
theoremₛ ja_tc_def_first_layer_l (Z : M.Models ZF) (wf : WellFounded M.mem)
    {ω X S z one C D : M.Domain} (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (tc : Tc_d X S) (zero : ∀ y, ¬ M.mem y z) (next : M.SuccessorOf one z)
    (hC : Ja_value_d S one C) (hD : Jdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω X D) :
    M.MemberSubset S D ∧ M.MemberSubset D C := by
  classical
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  have xD : M.mem X D := by
    by_cases ne : ∃ x, M.mem x X
    · obtain ⟨x, hx⟩ := ne
      let hn : Nonempty {y : M.Domain // M.mem y X} := ⟨⟨x, hx⟩⟩
      let φ : UnarySchema 0 := { code := closedₛ .truth }
      let ρ : Env (rt_model_l X hn) 0 := ⟨Fin.elim0, fun _ => ⟨x, hx⟩⟩
      apply jdef_formula_mem_l Z hw tr hD hn φ ρ
      intro y
      refine ⟨fun hy => ⟨hy, ?_⟩, fun ⟨hy, _⟩ => hy⟩
      exact (UnarySchema.read_open .truth (by trivial) ρ ⟨y, hy⟩).mpr
        ((Formula.satisfies_truth_iff _).mpr trivial)
    · exact (jdef_empty_l Z hD (fun y hy => ne ⟨y, hy⟩) X).mpr rfl
  have hs := tc_eq_adjoin_transitive_l k tr tc
  have xd := (jdef_transitive_l Z hw tr hD).1
  refine ⟨fun y hy => ((hs y).mp hy).elim (xd y) (fun e => (k.1.eq_of_same_members y X e).symm ▸ xD), ?_⟩
  obtain ⟨A, ha⟩ := ja_value_exists_l S K z
  have step : Jh_step_d S C := (ja_zero_l S K zero ha) ▸
    ja_successor_l S K (Structure.IsOrdinal.of_no_members zero) next ha hC
  have spec := jh_step_spec_l K step
  exact jdef_subset_rud_l Z wf hw tr hD spec.1 (spec.2.1 X tc.2.1)
    (fun y hy => spec.2.1 y (tc.1 X tc.2.1 y hy))

end YesMetaZFC.SetTheory.InnerModel.Relative
