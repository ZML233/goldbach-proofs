import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefRankCut

/-! # 实际 Def 并类成员的对象语言公式 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

noncomputable def jpdef_member_m {n d} (P : UnarySchema n) (p : Fin n → Term d)
    (ω x : Term d) : Formula 1 d :=
  .existsE (.conj (KP.ord0_m .newest) (.existsE (.conj
    (jpdef_value_m (𝒞 := kpair_convention_l) P (fun i => (p i).weaken.weaken)
      ω.weaken.weaken (.bound 1) .newest) (.mem x.weaken.weaken .newest))))

@[simp] theoremₛ jpdef_member_m_freeClosed {n d} (P : UnarySchema n) (p : Fin n → Term d)
    (ω x : Term d) (hp : ∀ i, (p i).freeSupport = []) (hw : ω.freeSupport = [])
    (hx : x.freeSupport = []) : (jpdef_member_m P p ω x).FreeClosed := by
  have keep (t : Term d) (h : t.freeSupport = []) : t.weaken.weaken.freeSupport = [] :=
    (Definitional.Term.freeSupport_weaken _).trans ((Definitional.Term.freeSupport_weaken t).trans h)
  exact ⟨KP.ord0_m_freeClosed _ rfl,
    jpdef_value_m_freeClosed P _ _ _ _ (fun i => keep (p i) (hp i)) (keep ω hw) rfl rfl,
    ⟨keep x hx, rfl⟩⟩

theoremₛ jpdef_member_sat_l {n d} (P : UnarySchema n) (η : Env M d) (p : Fin n → Term d)
    (ω x : Term d) :
    Formula.satisfies η (jpdef_member_m P p ω x) ↔
      Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ⟨fun i => (p i).eval η, η.free⟩ (ω.eval η) (x.eval η) := by
  simp only [jpdef_member_m, Jpdef_member_d, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, KP.ord0_sat_l (ZF.modelsKP Z), jpdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1,
    Formula.satisfies_mem_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun ⟨a, oa, U, hU, hx⟩ => ⟨a, U, oa, hU, hx⟩,
    fun ⟨a, U, oa, hU, hx⟩ => ⟨a, oa, U, hU, hx⟩⟩

end YesMetaZFC.SetTheory.InnerModel
