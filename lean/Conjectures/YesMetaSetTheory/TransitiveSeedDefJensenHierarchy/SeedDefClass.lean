import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefOrdinals
import YesMetaZFC.SetTheory.InnerModel.RankClass

/-! # 传递种子的 Def 并类和有界定义 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

noncomputable def jrdef_member_m {d} (ω S x : Term d) : Formula 1 d :=
  .existsE (.conj (KP.ord0_m .newest) (.existsE (.conj
    (jrdef_value_m (C := kpair_convention_l) ω.weaken.weaken S.weaken.weaken (.bound 1) .newest)
    (.mem x.weaken.weaken .newest))))

theorem jrdef_member_m_freeClosed {d} (ω S x : Term d)
    (hω : ω.freeSupport = []) (hS : S.freeSupport = []) (hx : x.freeSupport = []) :
    (jrdef_member_m ω S x).FreeClosed := by
  have keep (t : Term d) (h : t.freeSupport = []) : t.weaken.weaken.freeSupport = [] :=
    (Definitional.Term.freeSupport_weaken _).trans ((Definitional.Term.freeSupport_weaken t).trans h)
  exact ⟨KP.ord0_m_freeClosed _ rfl,
    jrdef_value_m_freeClosed _ _ _ _ (keep ω hω) (keep S hS) rfl rfl, ⟨keep x hx, rfl⟩⟩

theorem jrdef_member_sat_l {d} (η : Env M d) (ω S x : Term d) :
    Formula.satisfies η (jrdef_member_m ω S x) ↔
      Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) (ω.eval η) (S.eval η) (x.eval η) := by
  simp only [jrdef_member_m, Jrdef_member_d, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, KP.ord0_sat_l (ZF.modelsKP Z),
    jrdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun ⟨a, oa, U, hU, hx⟩ => ⟨a, U, oa, hU, hx⟩,
    fun ⟨a, U, oa, hU, hx⟩ => ⟨a, oa, U, hU, hx⟩⟩

variable {ω S : M.Domain} (hw : M.IsOmega ω) (hS : M.TransitiveSet S)

def jrdef_model_l : Structure.{u} :=
  rc_model_l Z (Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S) (fun _ => jrdef_member_ordinal_l Z hw hS)


theorem jrdef_model_full_l (x : ((jrdef_model_l Z hw hS)).Domain) (y : M.Domain) :
    M.mem y x.val ↔ ∃ t : ((jrdef_model_l Z hw hS)).Domain, ((jrdef_model_l Z hw hS)).mem t x ∧ t.val = y :=
  ⟨fun h => ⟨⟨y, jrdef_member_trans_l Z hw hS x.property h⟩, h, rfl⟩,
    fun ⟨_, h, eq⟩ => eq ▸ h⟩

theorem jrdef_model_ext_l : Extensional ((jrdef_model_l Z hw hS)) := by
  refine ⟨fun x y eq => Subtype.ext (Z.1.eq_of_same_members x.val y.val fun t => ?_)⟩
  exact ⟨fun h => (eq ⟨t, jrdef_member_trans_l Z hw hS x.property h⟩).mp h,
    fun h => (eq ⟨t, jrdef_member_trans_l Z hw hS y.property h⟩).mpr h⟩

/-- 一个有界定义所得的实际集合，其所有成员已在并类中时，集合本身也属于并类。 -/
theoremₛ jrdef_bounded_result_l {d} (φ : Delta0UnarySchema d) (ρ : Env ((jrdef_model_l Z hw hS)) d)
    {Y : M.Domain}
    (hY : ∀ x, M.mem x Y ↔ φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) x)
    (inside : ∀ x, M.mem x Y → Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S x) :
    Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S Y := by
  let θ := image_env_l (N := M) Subtype.val ρ
  obtain_dep ⟨a, V, U, rank, lim, yv, pv, hU, cut, _⟩ :=
    jrdef_rank_cut_l Z (S := S) hw [] Y (θ.push ω).bound
  have ωU := (cut ω).mpr ⟨pv 0, jrdef_member_ordinal_l Z hw hS (hw.isOrdinal (ZF.modelsKP Z))⟩
  let ne : Nonempty {x : M.Domain // M.mem x U} := ⟨⟨ω, ωU⟩⟩
  let η : Env (rt_model_l U ne) d :=
    ⟨fun i => ⟨θ.bound i, (cut _).mpr ⟨pv i.succ, (ρ.bound i).property⟩⟩, fun _ => ⟨ω, ωU⟩⟩
  have test (x : M.Domain) :
      Formula.satisfies ((image_env_l (N := M) Subtype.val η).push x) φ.code.erase ↔
        φ.toUnarySchema.denote θ x :=
    (Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))).trans
      (UnarySchema.denote_iff φ.toUnarySchema θ x).symm
  obtain_dep ⟨b, ob, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) lim.1
  obtain ⟨D, hD⟩ := jrdef_value_exists_l Z ω S ob
  refine ⟨b, D, ob, hD, jdef_delta_mem_l Z hw (jrdef_value_trans_l Z hw hS hU)
    (jrdef_value_successor_l Z hw hS next hU hD) ne φ.code.erase φ.code.closed φ.delta0 η
    fun x => ?_⟩
  exact ⟨fun hx => ⟨(cut x).mpr ⟨v_transitive_l ((kp_pair_l (ZF.modelsKP Z))) rank Y yv x hx, inside x hx⟩,
    (test x).mpr ((hY x).mp hx)⟩, fun ⟨_, hx⟩ => (hY x).mpr ((test x).mp hx)⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
