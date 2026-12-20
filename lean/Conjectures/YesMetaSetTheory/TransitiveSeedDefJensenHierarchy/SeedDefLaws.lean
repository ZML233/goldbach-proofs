import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefHierarchy
import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.DefStepImage

/-! # 传递种子的 Def 层方程 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theorem jrdef_value_seed_l {ω S a U : M.Domain}
    (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) : M.MemberSubset S U :=
  fun x hx => (jrdef_value_equation_l Z hU x).mpr (Or.inl hx)

theorem jrdef_value_zero_l {ω S a U : M.Domain} (empty : ∀ x, ¬ M.mem x a)
    (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) : U = S := by
  apply Z.1.eq_of_same_members
  intro x
  exact (jrdef_value_equation_l Z hU x).trans
    ⟨fun h => h.elim id (fun ⟨b, _, _, hb, _⟩ => (empty b hb).elim), Or.inl⟩

theorem jrdef_value_mono_l {ω S a b U V : M.Domain} (sub : M.MemberSubset a b)
    (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) (hV : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b V) :
    M.MemberSubset U V := by
  intro x hx
  apply (jrdef_value_equation_l Z hV x).mpr
  rcases (jrdef_value_equation_l Z hU x).mp hx with hx | ⟨c, T, D, hc, steps⟩
  · exact Or.inl hx
  · exact Or.inr ⟨c, T, D, sub c hc, steps⟩

/-- 层的传递性来自背景模型的成员归纳。 -/
theoremₛ jrdef_value_trans_l {ω S a U : M.Domain} (hw : M.IsOmega ω)
    (hS : M.TransitiveSet S) (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) : M.TransitiveSet U := by
  let value : Formula 1 4 :=
    jrdef_value_m (C := kpair_convention_l) (.bound 2) (.bound 3) (.bound 1) .newest
  let transitive : Formula 1 4 :=
    .forallE (.imp (.mem .newest (.bound 1))
      (.forallE (.imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))))
  have cv : value.FreeClosed := jrdef_value_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have ct : transitive.FreeClosed := ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  let body : Formula 1 3 := .forallE (.imp value transitive)
  have closed : body.FreeClosed := ⟨cv, ct⟩
  let φ : UnarySchema 2 := ⟨closedₛ[closed] body⟩
  let η : Env M 2 := ⟨Fin.cases ω (fun _ => S), fun _ => S⟩
  have read (b : M.Domain) :
      φ.denote η b ↔ ∀ V, Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b V → M.TransitiveSet V := by
    refine (UnarySchema.read_open body closed η b).trans ?_
    simp only [body, value, transitive, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, jrdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1] <;> rfl
  have step (b : M.Domain) (ih : ∀ c, M.mem c b → φ.denote η c) : φ.denote η b := by
    apply (read b).mpr
    intro V hV x hx y hy
    apply (jrdef_value_equation_l Z hV y).mpr
    rcases (jrdef_value_equation_l Z hV x).mp hx with hx | ⟨c, T, D, hc, hT, hD, hx⟩
    · exact Or.inl (hS x hx y hy)
    · have tr := (read c).mp (ih c hc) T hT
      exact Or.inr ⟨c, T, D, hc, hT, hD, (jdef_transitive_l Z hw tr hD).2 x hx y hy⟩
  exact (read a).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ η step a) U hU

/-- 严格较早的层集合本身属于后来层。 -/
theorem jrdef_value_mem_l {ω S a b U V : M.Domain} (hw : M.IsOmega ω) (hS : M.TransitiveSet S)
    (ab : M.mem a b) (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) (hV : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b V) :
    M.mem U V := by
  obtain ⟨D, hD⟩ := jdef_exists_l Z ω U
  have mem := jdef_carrier_mem_l Z hw (jrdef_value_trans_l Z hw hS hU) hD
  exact (jrdef_value_equation_l Z hV U).mpr (Or.inr ⟨a, U, D, ab, hU, hD, mem⟩)

/-- 紧邻后继为同一背景模型计算的 Def。 -/
theorem jrdef_value_successor_l {ω S a b U V : M.Domain}
    (hw : M.IsOmega ω) (hS : M.TransitiveSet S) (next : M.SuccessorOf b a)
    (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) (hV : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b V) :
    Jdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U V := by
  obtain ⟨D, hD⟩ := jdef_exists_l Z ω U
  have inc := (jdef_transitive_l Z hw (jrdef_value_trans_l Z hw hS hU) hD).1
  have eq : V = D := Z.1.eq_of_same_members V D fun x => by
    constructor
    · intro hx
      rcases (jrdef_value_equation_l Z hV x).mp hx with hx | ⟨c, T, E, hc, hT, hE, hx⟩
      · exact inc x (jrdef_value_seed_l Z hU x hx)
      · rcases (next c).mp hc with ca | same
        · exact inc x ((jrdef_value_equation_l Z hU x).mpr (.inr ⟨c, T, E, ca, hT, hE, hx⟩))
        · have eqIndex := Z.1.eq_of_same_members c a same
          subst c
          have eqCarrier := jrdef_value_unique_l Z hT hU
          subst T
          exact jdef_unique_l Z hE hD ▸ hx
    · intro hx
      exact (jrdef_value_equation_l Z hV x).mpr (.inr ⟨a, U, D, next.predecessor_mem, hU, hD, hx⟩)
  exact eq.symm ▸ hD

/-- 在非零极限序数处，逐元素计算以前各层集合之并。 -/
theorem jrdef_value_limit_l {ω S a U : M.Domain} (lim : M.IsLimitOrdinal a)
    (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) (x : M.Domain) :
    M.mem x U ↔ ∃ b V, M.mem b a ∧ Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b V ∧ M.mem x V := by
  constructor
  · intro hx
    rcases (jrdef_value_equation_l Z hU x).mp hx with hx | ⟨b, V, D, hb, hV, hD, hx⟩
    · obtain ⟨c, hc⟩ := lim.2.1
      obtain ⟨T, hT⟩ := jrdef_value_exists_l Z ω S (lim.1.mem hc)
      exact ⟨c, T, hc, hT, jrdef_value_seed_l Z hT x hx⟩
    · obtain ⟨c, hc, bc⟩ := lim.2.2 b hb
      obtain ⟨T, hT⟩ := jrdef_value_exists_l Z ω S (lim.1.mem hc)
      exact ⟨c, T, hc, hT, (jrdef_value_equation_l Z hT x).mpr (.inr ⟨b, V, D, bc, hV, hD, hx⟩)⟩
  · rintro ⟨b, V, hb, hV, hx⟩
    exact jrdef_value_mono_l Z (lim.1.transitive b hb) hV hU x hx

end YesMetaZFC.SetTheory.InnerModel.Relative
