import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefDelta
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefRankCut

/-! # 带谓词 Def 层的精确序数高度 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

/-- 第 a 层中的序数恰为 a 的成员。反向包含对层号归纳，在前驱载体上取出全部序数。 -/
theoremₛ jpdef_ordinal_height_zf_l {ω a U x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U)
    (ox : M.IsOrdinal x) : M.mem x U ↔ M.mem x a := by
  have forwards {b D t : M.Domain} (ob : M.IsOrdinal b)
      (hD : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b D) (ot : M.IsOrdinal t) (ht : M.mem t D) : M.mem t b := by
    obtain ⟨V, rank⟩ := ZF.v_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z ob
    exact ZF.v_ordinal_height_l Z rank ot (jpdef_value_rank_subset_zf_l Z P ρ hD rank t ht)
  refine ⟨forwards oa hU ox, ?_⟩
  let slots (i : Fin n) : Term (n + 3) := .bound i.succ.succ.succ
  let value : Formula 1 (n + 3) :=
    jpdef_value_m (𝒞 := kpair_convention_l) P slots (.bound 2) (.bound 1) .newest
  let subset : Formula 1 (n + 3) :=
    .forallE (.imp (.mem .newest (.bound 2)) (.mem .newest (.bound 1)))
  have cv : value.FreeClosed :=
    jpdef_value_m_freeClosed P slots _ _ _ (fun _ => rfl) rfl rfl rfl
  have cs : subset.FreeClosed := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  let body : Formula 1 (n + 2) :=
    .imp (KP.ord0_m .newest) (.forallE (.imp value subset))
  have closed : body.FreeClosed := ⟨KP.ord0_m_freeClosed _ rfl, cv, cs⟩
  let φ : UnarySchema (n + 1) := ⟨closedₛ[closed] body⟩
  let env := ρ.push ω
  have read (b : M.Domain) : φ.denote env b ↔
      (M.IsOrdinal b → ∀ D, Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b D → M.MemberSubset b D) := by
    refine (UnarySchema.read_open body closed env b).trans ?_
    simp only [body, value, subset, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      KP.ord0_sat_l (ZF.modelsKP Z), jpdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1] <;> rfl
  have inductionStep (b : M.Domain) (ih : ∀ c, M.mem c b → φ.denote env c) :
      φ.denote env b := by
    apply (read b).mpr
    intro ob D hd t tb
    have ot := ob.mem tb
    obtain ⟨S, hs⟩ := jpdef_value_exists_l Z P ρ ω ot
    obtain ⟨T, hT⟩ := jpdef_next_exists_l Z P ρ ω S
    obtain_dep ⟨R, trace, step⟩ := hT
    have sub := (read t).mp (ih t tb) ot S hs
    have hit : M.mem t T := by
      by_cases nonempty : Nonempty {y : M.Domain // M.mem y S}
      · have witness := nonempty
        obtain ⟨u⟩ := witness
        let η : Env (rt_model_l S nonempty) 0 := ⟨Fin.elim0, fun _ => u⟩
        refine jpdef_delta_mem_l Z nonempty hw (jpdef_value_trans_induction_l Z P ρ hw hs)
          (fun v hv => ((trace v).mp hv).1) step (KP.ord0_m .newest)
          (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _) η ?_
        intro y
        have test : Formula.satisfies ((image_env_l (N := M) Subtype.val η).push y)
            (KP.ord0_m .newest) ↔ M.IsOrdinal y :=
          KP.ord0_sat_l (ZF.modelsKP Z) _ .newest
        exact ⟨fun yt => ⟨sub y yt, test.mpr (ot.mem yt)⟩,
          fun ⟨ys, hy⟩ => forwards ot hs (test.mp hy) ys⟩
      · have empty (y : M.Domain) (yt : M.mem y t) : False :=
          nonempty ⟨⟨y, sub y yt⟩⟩
        exact (step t).mpr ⟨fun y yt => (empty y yt).elim, Or.inl empty⟩
    exact (jpdef_value_equation_l Z P ρ hd t).mpr ⟨t, tb, S, T, hs, ⟨R, trace, step⟩, hit⟩
  exact (read a).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ env inductionStep a) oa U hU x

theoremₛ jpdef_ordinal_height_l (_wf : WellFounded M.mem) {ω a U x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U)
    (ox : M.IsOrdinal x) : M.mem x U ↔ M.mem x a :=
  jpdef_ordinal_height_zf_l Z P ρ hw oa hU ox

/-- 每个背景序数都属于实际带谓词 Def 并类。 -/
theoremₛ jpdef_member_ordinal_zf_l {ω a : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) : Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a := by
  obtain_dep ⟨b, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain ⟨U, hU⟩ := jpdef_value_exists_l Z P ρ ω ob
  exact ⟨b, U, ob, hU, (jpdef_ordinal_height_zf_l Z P ρ hw ob hU oa).mpr succ.predecessor_mem⟩

theoremₛ jpdef_member_ordinal_l (_wf : WellFounded M.mem) {ω a : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) : Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a :=
  jpdef_member_ordinal_zf_l Z P ρ hw oa

end YesMetaZFC.SetTheory.InnerModel
