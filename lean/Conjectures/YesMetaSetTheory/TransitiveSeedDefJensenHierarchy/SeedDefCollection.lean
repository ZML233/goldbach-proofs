import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefRelativeTruth
import YesMetaZFC.Model.SetTheory.KPInduction

/-! # Def 并类中的集合收集与成员归纳 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω S : M.Domain} (hw : M.IsOmega ω) (hS : M.TransitiveSet S)

/-- 在实际 Def 秩切片内收集任意一阶全定义关系的见证。 -/
theoremₛ jrdef_model_collection_l {n} (φ : BinarySchema n) (ρ : Env ((jrdef_model_l Z hw hS)) n) (X : ((jrdef_model_l Z hw hS)).Domain)
    (total : ∀ x, ((jrdef_model_l Z hw hS)).mem x X → ∃ y, φ.denote ρ x y) :
    ∃ Y : ((jrdef_model_l Z hw hS)).Domain, ∀ x, ((jrdef_model_l Z hw hS)).mem x X → ∃ y, ((jrdef_model_l Z hw hS)).mem y Y ∧ φ.denote ρ x y := by
  let θ := ((image_env_l (N := M) Subtype.val ρ).push S).push ω
  let v : Fin (n + 2) → Term (n + 4) :=
    Fin.cases .newest (Fin.cases (.bound 1) (fun i => .bound i.succ.succ.succ.succ))
  obtain ⟨q, cq, read⟩ := jrdef_relative_l Z hw hS φ.code.erase φ.code.closed
    (.bound 2) (.bound 3) v rfl rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  let g := jrdef_member_m (.bound 2 : Term (n + 4)) (.bound 3) .newest
  have cg := jrdef_member_m_freeClosed (.bound 2 : Term (n + 4)) (.bound 3) .newest rfl rfl rfl
  let ψ : UnarySchema (n + 3) := ⟨closedₛ[⟨cg, cq⟩] .conj g q⟩
  have sat (x y : M.Domain) : ψ.denote (θ.push x) y ↔
      Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S y ∧ Formula.satisfies ((θ.push x).push y) q := by
    refine (UnarySchema.read_open (.conj g q) ⟨cg, cq⟩ (θ.push x) y).trans ?_
    simp only [Formula.satisfies_conj_iff, g, jrdef_member_sat_l Z] <;> rfl
  have transport (x y : ((jrdef_model_l Z hw hS)).Domain) :
      Formula.satisfies ((θ.push x.val).push y.val) q ↔ φ.denote ρ x y :=
    (read _ ((ρ.push x).push y) rfl rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))).trans
      (BinarySchema.denote_iff φ ρ x y).symm
  let f : Σ d, UnarySchema d := ⟨n + 3, ψ⟩
  obtain_dep ⟨a, V, U, rank, lim, xv, pv, hU, cut, close⟩ :=
    jrdef_rank_cut_l Z (S := S) hw [f] X.val θ.bound
  let Y : ((jrdef_model_l Z hw hS)).Domain := ⟨U, jrdef_layer_member_l Z hw hS lim.1 hU⟩
  refine ⟨Y, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := total x hx
  have inside := v_transitive_l ((kp_pair_l (ZF.modelsKP Z))) rank X.val xv x.val hx
  have test : f.2.denote (θ.push x.val) y.val :=
    (sat x.val y.val).mpr ⟨y.property, (transport x y).mpr hy⟩
  obtain ⟨t, tv, hit⟩ := close f (List.mem_cons_self ..) (θ.push x.val) (Fin.cases inside pv)
    ⟨y.val, test⟩
  obtain ⟨ht, value⟩ := (sat x.val t).mp hit
  let z : ((jrdef_model_l Z hw hS)).Domain := ⟨t, ht⟩
  exact ⟨z, (cut t).mpr ⟨tv, ht⟩, (transport x z).mp value⟩

/-- 把 Def 并类中的归纳式相对化，在背景模型中作成员归纳。 -/
theoremₛ jrdef_model_mem_ind_l : Mem_ind_d ((jrdef_model_l Z hw hS)) := by
  intro n φ ρ step a
  let θ := ((image_env_l (N := M) Subtype.val ρ).push S).push ω
  let v : Fin (n + 1) → Term (n + 3) :=
    Fin.cases .newest (fun i => .bound i.succ.succ.succ)
  obtain ⟨q, cq, read⟩ := jrdef_relative_l Z hw hS φ.code.erase φ.code.closed
    (.bound 1) (.bound 2) v rfl rfl (Fin.cases rfl (fun _ => rfl))
  let g := jrdef_member_m (.bound 1 : Term (n + 3)) (.bound 2) .newest
  have cg := jrdef_member_m_freeClosed (.bound 1 : Term (n + 3)) (.bound 2) .newest rfl rfl rfl
  let ψ : UnarySchema (n + 2) := ⟨closedₛ[⟨cg, cq⟩] .imp g q⟩
  have sat (x : M.Domain) : ψ.denote θ x ↔
      (Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S x → Formula.satisfies (θ.push x) q) := by
    refine (UnarySchema.read_open (.imp g q) ⟨cg, cq⟩ θ x).trans ?_
    simp only [Formula.satisfies_imp_iff, g, jrdef_member_sat_l Z] <;> rfl
  have truth (x : ((jrdef_model_l Z hw hS)).Domain) : Formula.satisfies (θ.push x.val) q ↔ φ.denote ρ x :=
    (read _ (ρ.push x) rfl rfl (Fin.cases rfl (fun _ => rfl))).trans
      (UnarySchema.denote_iff φ ρ x).symm
  have ind : Mem_ind_d M := (KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2
  refine (truth a).mp ((sat a.val).mp (ind ψ θ ?_ a.val) a.property)
  intro x ih
  apply (sat x).mpr
  intro hx
  let y : ((jrdef_model_l Z hw hS)).Domain := ⟨x, hx⟩
  exact (truth y).mpr (step y fun z zy =>
    (truth z).mp ((sat z.val).mp (ih z.val zy) z.property))

end YesMetaZFC.SetTheory.InnerModel.Relative
