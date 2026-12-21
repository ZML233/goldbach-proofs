import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefRudBound

/-! # Def 层收集实际 Jensen 后继与极限

有限微历史及宏层前缀都有有界校验。先把校验记录放在包含旧层的载体，
再在实际 Def 后继收集目标 Jensen 层。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (h : M.Models KP) in
private set_predicate Def_ra_reach_d / def_ra_reach_m (E X C t) in M using h, h.1 :=
  ⟪∃ n ∈ C, ∃ F ∈ C, Ra_prefix_d(E, X, C, n, F) ∧
    ∃ i ∈ n, ∃ U ∈ C, rd_entry0_sat_l(i, U, F) ∧ t ∈ U⟫

private theoremₛ def_ra_reach_delta_l {n} (E X C t : Term n) :
    (def_ra_reach_m E X C t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ra_prefix_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))))))

include Z in
private theoremₛ def_ra_reach_iff_l {E X C Y : M.Domain}
    (tx : M.TransitiveSet X) (step : Ja_step_d E X Y)
    (inside : M.MemberSubset Y C) (t : M.Domain) :
    M.mem t Y ↔ Def_ra_reach_d E X C t := by
  constructor
  · intro ht
    obtain_dep ⟨_, _, _, _, _, _, reach⟩ := (ra_macro_iff_l Z).mpr ⟨tx, step⟩
    obtain_dep ⟨n, hn, F, hF, history, i, ni, U, hU, row, htU⟩ := reach t ht
    have fn : Fn0_d n C F := history.2.1.retarget_l
      (fun _ _ row => inside _ (history.2.1.bound_l row).2)
    refine ⟨n, inside n hn, F, inside F hF, ⟨history.1, fn, history.2.2.1, ?_⟩,
      i, ni, U, inside U hU, row, htU⟩
    intro a ha b hb next V _ W _ va wb
    obtain_dep ⟨S, hS, T, hT, succ, expanded, cut⟩ := history.2.2.2 a ha b hb next V
      (history.2.1.bound_l va).2 W (history.2.1.bound_l wb).2 va wb
    exact ⟨S, inside S hS, T, inside T hT, succ, expanded, cut⟩
  · rintro ⟨n, _, F, _, history, i, _, U, _, row, htU⟩
    obtain_dep ⟨ω, hw, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
    obtain_dep ⟨P, G, hg, zero, succ, _, _, read⟩ := ja_step_finite_l Z hw tx step
    refine (read t).mpr ⟨i, U, ra_finite_agree_l Z hw history.1 history.2.1 ?_ ?_ hg zero succ i U row, htU⟩
    · obtain_dep ⟨e, _, empty, ex⟩ := history.2.2.1
      exact ⟨e, empty, ex⟩
    · intro a ha b hb next V hV W hW va wb
      obtain_dep ⟨S, _, T, _, adj, expanded, cut⟩ := history.2.2.2 a ha b hb next V hV W hW va wb
      exact ⟨S, T, adj, expanded, cut⟩

variable (h : M.Models KP) in
private set_predicate Def_ra_history_member_d / def_ra_history_member_m (E β C t) in M using h :=
  ⟪∃ i ∈ β, ∃ U ∈ C, ∃ F ∈ C, Ra_history_d(E, i, U, F) ∧ t ∈ U⟫

private theoremₛ def_ra_history_member_delta_l {n} (E β C t : Term n) :
    (def_ra_history_member_m E β C t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (ra_history_delta_l ..) (.mem _ _))))

variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

/-- 从同一个 Def 载体内的实际微历史收集 Jensen 宏后继。载体的
    两个直接 Def 后继足以把宏后继本身纳入。 -/
theoremₛ jpdef_jensen_macro_mem_l {ω α β γ C B D E X Y : M.Domain}
    (hw : M.IsOmega ω) (c : Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) P ρ ω α C)
    (b : Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) P ρ ω β B) (d : Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) P ρ ω γ D)
    (ab : M.SuccessorOf β α) (bd : M.SuccessorOf γ β)
    (closed : Ra_closed_d E C) (eC : M.mem E C) (xC : M.mem X C)
    (tx : M.TransitiveSet X) (step : Ja_step_d E X Y) : M.mem Y D := by
  have trC := jpdef_value_trans_induction_l Z P ρ hw c
  have trB := jpdef_value_trans_induction_l Z P ρ hw b
  have cB := (jpdef_successor_trace_zf_l Z P ρ hw ab c b).1
  obtain_dep ⟨T, marked, successor⟩ := jpdef_value_successor_zf_l Z P ρ hw bd b d
  have sub : M.MemberSubset Y C := ja_step_le_l (ZF.models_kpi_l Z) (trC X xC) xC closed step
  let ne : Nonempty {u : M.Domain // M.mem u B} := ⟨⟨C, cB⟩⟩
  let env : Env (rt_model_l B ne) 3 :=
    ⟨Fin.cases ⟨C, cB⟩ (Fin.cases ⟨X, trB C cB X xC⟩ (fun _ => ⟨E, trB C cB E eC⟩)),
      fun _ => ⟨C, cB⟩⟩
  let f : Formula 1 4 := def_ra_reach_m (.bound 3) (.bound 2) (.bound 1) .newest
  have proof : f.FreeClosed := def_ra_reach_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  refine jpdef_delta_mem_l Z ne hw trB (fun x hx => ((marked x).mp hx).1) successor f proof
    (def_ra_reach_delta_l ..) env ?_
  intro t
  have read : Formula.satisfies ((image_env_l (N := M) Subtype.val env).push t) f ↔
      Def_ra_reach_d E X C t := by
    simp only [f, def_ra_reach_sat_l (ZF.modelsKP Z)] <;> rfl
  exact ⟨fun ht => ⟨trB C cB t (sub t ht), read.mpr ((def_ra_reach_iff_l Z tx step sub t).mp ht)⟩,
    fun ⟨_, ht⟩ => (def_ra_reach_iff_l Z tx step sub t).mpr (read.mp ht)⟩

/-- 在旧 Jensen 层都已属于同一 Def 载体时收集实际极限层。调用
    层内前缀的有界判定，收集出来的集合仍为原极限。 -/
theoremₛ jpdef_jensen_limit_mem_l {ω α β γ C B D E ℓ Y : M.Domain}
    (hw : M.IsOmega ω) (c : Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) P ρ ω α C)
    (b : Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) P ρ ω β B) (d : Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) P ρ ω γ D)
    (ab : M.SuccessorOf β α) (bd : M.SuccessorOf γ β)
    (closed : Ra_closed_d E C) (eC : M.mem E C) (ℓB : M.mem ℓ B)
    (lim : M.IsLimitOrdinal ℓ) (level : Ja_value_d E ℓ Y)
    (earlier : ∀ i U, M.mem i ℓ → Ja_value_d E i U → M.mem U C) : M.mem Y D := by
  have trC := jpdef_value_trans_induction_l Z P ρ hw c
  have trB := jpdef_value_trans_induction_l Z P ρ hw b
  have cB := (jpdef_successor_trace_zf_l Z P ρ hw ab c b).1
  obtain_dep ⟨T, marked, successor⟩ := jpdef_value_successor_zf_l Z P ρ hw bd b d
  let ne : Nonempty {u : M.Domain // M.mem u B} := ⟨⟨C, cB⟩⟩
  let env : Env (rt_model_l B ne) 3 :=
    ⟨Fin.cases ⟨C, cB⟩ (Fin.cases ⟨ℓ, ℓB⟩ (fun _ => ⟨E, trB C cB E eC⟩)),
      fun _ => ⟨C, cB⟩⟩
  let f : Formula 1 4 := def_ra_history_member_m (.bound 3) (.bound 2) (.bound 1) .newest
  have proof : f.FreeClosed := def_ra_history_member_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  refine jpdef_delta_mem_l Z ne hw trB (fun x hx => ((marked x).mp hx).1) successor f proof
    (def_ra_history_member_delta_l ..) env ?_
  intro t
  have read : Formula.satisfies ((image_env_l (N := M) Subtype.val env).push t) f ↔
      Def_ra_history_member_d E ℓ C t := by
    simp only [f, def_ra_history_member_sat_l (ZF.modelsKP Z)] <;> rfl
  constructor
  · intro ht
    obtain_dep ⟨i, iℓ, U, hU, tU⟩ := (ja_limit_l (ZF.models_kpi_l Z) lim level t).mp ht
    have UC := earlier i U iℓ hU
    obtain_dep ⟨F, FC, history⟩ := ra_history_local_l Z (lim.1.mem iℓ) hU UC trC closed
    exact ⟨trB C cB t (trC U UC t tU), read.mpr ⟨i, iℓ, U, UC, F, FC, history, tU⟩⟩
  · rintro ⟨_, test⟩
    obtain_dep ⟨i, iℓ, U, _, F, _, history, tU⟩ := read.mp test
    exact (ja_limit_l (ZF.models_kpi_l Z) lim level t).mpr ⟨i, iℓ, U, (ra_history_sound_l Z history).1, tU⟩

end YesMetaZFC.SetTheory.InnerModel
