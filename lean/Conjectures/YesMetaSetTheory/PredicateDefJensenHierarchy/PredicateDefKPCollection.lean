import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefClass
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefMemberSyntax

/-! # 带谓词 Def 并类的有界收集 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)
section Reduct
variable {ω : M.Domain} (hw : M.IsOmega ω)

/-- 把并类成员资格与有界矩阵合成一个查询，在实际 Def 秩切片中收集见证。 -/
theoremₛ jpdef_reduct_collection_l {d} (φ : Delta0BinarySchema d)
    (η : Env ((jpdef_reduct_l Z P ρ hw)) d) (X : ((jpdef_reduct_l Z P ρ hw)).Domain)
    (total : ∀ x, ((jpdef_reduct_l Z P ρ hw)).mem x X → ∃ y, φ.toBinarySchema.denote η x y) :
    ∃ Y : ((jpdef_reduct_l Z P ρ hw)).Domain, ∀ x, ((jpdef_reduct_l Z P ρ hw)).mem x X →
      ∃ y, ((jpdef_reduct_l Z P ρ hw)).mem y Y ∧ φ.toBinarySchema.denote η x y := by
  let θ := image_env_l (M := (jpdef_reduct_l Z P ρ hw)) (N := M) Subtype.val η
  let base : Env M (d + n) := ⟨Fin.addCases θ.bound ρ.bound, ρ.free⟩
  let params := base.push ω
  let v (i : Fin d) : Term (d + n + 3) := .bound (i.castAdd n).succ.succ.succ
  let p (i : Fin n) : Term (d + n + 3) := .bound (i.natAdd d).succ.succ.succ
  let g := jpdef_member_m P p (.bound 2) .newest
  let f := binary_pred_m φ.toBinarySchema v (.bound 1) .newest
  have cg : g.FreeClosed := jpdef_member_m_freeClosed P p _ _ (fun _ => rfl) rfl rfl
  have cf : f.FreeClosed := binary_pred_closed_l φ.toBinarySchema v _ _ (fun _ => rfl) rfl rfl
  let ψ : UnarySchema (d + n + 2) := ⟨closedₛ[⟨cg, cf⟩] .conj g f⟩
  have sat (x y : M.Domain) : ψ.denote (params.push x) y ↔
      Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω y ∧ φ.toBinarySchema.denote θ x y := by
    let σ := (params.push x).push y
    have vp (i : Fin d) : (v i).eval σ = θ.bound i := by
      change Fin.addCases θ.bound ρ.bound (i.castAdd n) = θ.bound i
      exact Fin.addCases_left i
    have pp (i : Fin n) : (p i).eval σ = ρ.bound i := by
      change Fin.addCases θ.bound ρ.bound (i.natAdd d) = ρ.bound i
      exact Fin.addCases_right i
    have same : (⟨fun i => (p i).eval σ, σ.free⟩ : Env M n) = ρ := by
      rw [Env.mk.injEq]
      exact ⟨funext pp, rfl⟩
    have guard : Formula.satisfies σ g ↔ Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω y := by
      change Formula.satisfies σ (jpdef_member_m P p (.bound 2) .newest) ↔ _
      rw [jpdef_member_sat_l Z, same] <;> rfl
    have body : Formula.satisfies σ f ↔ φ.toBinarySchema.denote θ x y := by
      refine (binary_pred_sat_l φ.toBinarySchema σ v (.bound 1) .newest).trans ?_
      simp only [BinarySchema.denote_iff]
      exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (Fin.cases rfl vp)))
    refine (UnarySchema.read_open (.conj g f) ⟨cg, cf⟩ (params.push x) y).trans ?_
    simpa only [Formula.satisfies_conj_iff, σ] using and_congr guard body
  have absolute (x y : ((jpdef_reduct_l Z P ρ hw)).Domain) : φ.toBinarySchema.denote η x y ↔
      φ.toBinarySchema.denote θ x.val y.val := by
    have h := jpdef_reduct_delta_l Z P ρ hw φ.delta0 ((η.push x).push y)
    rw [image_env_push_l (M := (jpdef_reduct_l Z P ρ hw)) (N := M) Subtype.val (η.push x) y,
      image_env_push_l (M := (jpdef_reduct_l Z P ρ hw)) (N := M) Subtype.val η x] at h
    simpa only [BinarySchema.denote_iff] using h
  let q : Σ j, UnarySchema j := ⟨d + n + 2, ψ⟩
  obtain_dep ⟨r, V, U, rank, lim, xv, pv, hU, cut, close⟩ :=
    jpdef_rank_cut_zf_l Z P ρ hw [q] X.val params.bound
  let Y : ((jpdef_reduct_l Z P ρ hw)).Domain := ⟨U, jpdef_layer_member_zf_l Z P ρ hw lim.1 hU⟩
  refine ⟨Y, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := total x hx
  have inside : M.mem x.val V := v_transitive_l ((kp_pair_l (ZF.modelsKP Z))) rank X.val xv x.val hx
  have valid : q.2.denote (params.push x.val) y.val :=
    (sat x.val y.val).mpr ⟨y.property, (absolute x y).mp hy⟩
  obtain ⟨t, tv, test⟩ := close q (List.mem_cons_self ..) (params.push x.val) (Fin.cases inside pv)
    ⟨y.val, valid⟩
  obtain ⟨ht, rel⟩ := (sat x.val t).mp test
  let z : ((jpdef_reduct_l Z P ρ hw)).Domain := ⟨t, ht⟩
  exact ⟨z, (cut t).mpr ⟨tv, ht⟩, (absolute x z).mpr rel⟩

end Reduct

section Model
variable (wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω)

theoremₛ jpdef_model_collection_l {d} (φ : Delta0BinarySchema d)
    (η : Env ((jpdef_model_l Z P ρ wf hw)) d) (X : ((jpdef_model_l Z P ρ wf hw)).Domain)
    (total : ∀ x, ((jpdef_model_l Z P ρ wf hw)).mem x X → ∃ y, φ.toBinarySchema.denote η x y) :
    ∃ Y : ((jpdef_model_l Z P ρ wf hw)).Domain, ∀ x, ((jpdef_model_l Z P ρ wf hw)).mem x X →
      ∃ y, ((jpdef_model_l Z P ρ wf hw)).mem y Y ∧ φ.toBinarySchema.denote η x y :=
  jpdef_reduct_collection_l Z P ρ hw φ η X total

end Model

end YesMetaZFC.SetTheory.InnerModel
