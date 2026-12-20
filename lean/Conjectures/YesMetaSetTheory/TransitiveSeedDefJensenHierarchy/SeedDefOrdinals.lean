import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefRankCut

/-! # 传递种子的 Def 并类包含背景的全部序数 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 以传递载体内的有限参数作有界定义，背景真值给出实际 Def 后继的成员。 -/
theoremₛ jdef_delta_mem_l {ω U D Y : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet U) (hd : Jdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U D)
    (ne : Nonempty {x : M.Domain // M.mem x U}) {n}
    (f : Formula 1 (n + 1)) (closed : f.FreeClosed) (delta : f.IsDelta0)
    (ρ : Env (rt_model_l U ne) n)
    (cut : ∀ x : M.Domain, M.mem x Y ↔ ∃ _ : M.mem x U,
      Formula.satisfies ((image_env_l (N := M) Subtype.val ρ).push x) f) :
    M.mem Y D := by
  let φ : UnarySchema n := ⟨closedₛ[closed] f⟩
  apply jdef_formula_mem_l Z hw tr hd ne φ ρ
  intro x
  refine (cut x).trans (exists_congr fun hx => ?_)
  apply Iff.symm
  refine (UnarySchema.read_open f closed ρ ⟨x, hx⟩).trans ?_
  rw [← image_env_push_l (N := M) Subtype.val ρ (⟨x, hx⟩ : (rt_model_l U ne).Domain)]
  exact rt_model_delta_l tr ne delta (ρ.push ⟨x, hx⟩)

private theoremₛ jdef_ordinal_mem_l {ω b U D : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (tr : M.TransitiveSet U)
    (sub : M.MemberSubset b U) (step : Jdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U D) :
    M.mem b D := by
  classical
  by_cases inside : M.mem b U
  · exact (jdef_transitive_l Z hw tr step).1 b inside
  · have cut (x : M.Domain) : M.mem x b ↔ M.mem x U ∧ M.IsOrdinal x := by
      refine ⟨fun xb => ⟨sub x xb, ob.mem xb⟩, ?_⟩
      rintro ⟨xu, ox⟩
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox ob with eq | xb | bx
      · exact (inside (eq ▸ xu)).elim
      · exact xb
      · exact (inside (tr x xu b bx)).elim
    by_cases ne : Nonempty {x : M.Domain // M.mem x U}
    · have witness := ne
      obtain ⟨u⟩ := witness
      let ρ : Env (rt_model_l U ne) 0 := ⟨Fin.elim0, fun _ => u⟩
      refine jdef_delta_mem_l Z hw tr step ne (KP.ord0_m .newest)
        (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _) ρ (fun x => ?_)
      have read : Formula.satisfies ((image_env_l (N := M) Subtype.val ρ).push x)
          (KP.ord0_m .newest) ↔ M.IsOrdinal x :=
        KP.ord0_sat_l (ZF.modelsKP Z) _ .newest
      exact (cut x).trans ⟨fun ⟨xu, ox⟩ => ⟨xu, read.mpr ox⟩,
        fun ⟨xu, hx⟩ => ⟨xu, read.mp hx⟩⟩
    · exact (step b).mpr ⟨sub, Or.inl fun x xb => ne ⟨⟨x, sub x xb⟩⟩⟩

/-- 每个内部序数 a 的全部成员都属于第 a 个 Def 层。
    若某个前驱序数尚未出现，它恰由前驱 Def 层中的序数切出。 -/
theoremₛ jrdef_value_ordinal_subset_l {ω S a U : M.Domain} (hw : M.IsOmega ω)
    (hS : M.TransitiveSet S) (oa : M.IsOrdinal a)
    (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) : M.MemberSubset a U := by
  let value : Formula 1 4 :=
    jrdef_value_m (C := kpair_convention_l) (.bound 2) (.bound 3) (.bound 1) .newest
  let subset : Formula 1 4 := .forallE (.imp (.mem .newest (.bound 2)) (.mem .newest (.bound 1)))
  let body : Formula 1 3 := .imp (KP.ord0_m .newest) (.forallE (.imp value subset))
  have cv : value.FreeClosed := jrdef_value_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have cs : subset.FreeClosed := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have closed : body.FreeClosed := ⟨KP.ord0_m_freeClosed _ rfl, cv, cs⟩
  let φ : UnarySchema 2 := ⟨closedₛ[closed] body⟩
  let η : Env M 2 := ⟨Fin.cases ω (fun _ => S), fun _ => S⟩
  have read (b : M.Domain) : φ.denote η b ↔
      (M.IsOrdinal b → ∀ D, Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b D → M.MemberSubset b D) := by
    refine (UnarySchema.read_open body closed η b).trans ?_
    simp only [body, value, subset, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, KP.ord0_sat_l (ZF.modelsKP Z), jrdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1] <;> rfl
  have step (b : M.Domain) (ih : ∀ c, M.mem c b → φ.denote η c) : φ.denote η b := by
    apply (read b).mpr
    intro ob D hD c cb
    have oc := ob.mem cb
    obtain ⟨U, hU⟩ := jrdef_value_exists_l Z ω S oc
    obtain ⟨T, hT⟩ := jdef_exists_l Z ω U
    have inc := (read c).mp (ih c cb) oc U hU
    have tr := jrdef_value_trans_l Z hw hS hU
    exact (jrdef_value_equation_l Z hD c).mpr
      (.inr ⟨c, U, T, cb, hU, hT, jdef_ordinal_mem_l Z hw oc tr inc hT⟩)
  exact (read a).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ η step a) oa U hU

theorem jrdef_member_ordinal_l {ω S a : M.Domain} (hw : M.IsOmega ω)
    (hS : M.TransitiveSet S) (oa : M.IsOrdinal a) : Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S a := by
  obtain ⟨b, ob, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain ⟨U, hU⟩ := jrdef_value_exists_l Z ω S ob
  exact ⟨b, U, ob, hU, jrdef_value_ordinal_subset_l Z hw hS ob hU a next.predecessor_mem⟩

theorem jrdef_member_trans_l {ω S x y : M.Domain} (hw : M.IsOmega ω)
    (hS : M.TransitiveSet S) (hx : Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S x) (hy : M.mem y x) :
    Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S y := by
  obtain ⟨a, U, oa, hU, xu⟩ := hx
  exact ⟨a, U, oa, hU, jrdef_value_trans_l Z hw hS hU x xu y hy⟩

theorem jrdef_layer_member_l {ω S a U : M.Domain} (hw : M.IsOmega ω)
    (hS : M.TransitiveSet S) (oa : M.IsOrdinal a) (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) :
    Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S U := by
  obtain ⟨b, ob, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain ⟨D, hD⟩ := jrdef_value_exists_l Z ω S ob
  exact ⟨b, D, ob, hD, jrdef_value_mem_l Z hw hS next.predecessor_mem hU hD⟩

theorem jrdef_member_seed_l {ω S : M.Domain} (hw : M.IsOmega ω)
    (hS : M.TransitiveSet S) : Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S S := by
  obtain ⟨e, he⟩ := KP.exists_empty (ZF.modelsKP Z)
  have oe := Structure.IsOrdinal.of_no_members he
  obtain ⟨U, hU⟩ := jrdef_value_exists_l Z ω S oe
  have eq := jrdef_value_zero_l Z he hU
  subst U
  exact jrdef_layer_member_l Z hw hS oe hU

end YesMetaZFC.SetTheory.InnerModel.Relative
