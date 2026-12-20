import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefRelativization
import YesMetaZFC.Model.SetTheory.KPInduction

/-! # Def 并类的内部成员归纳 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)
variable {ω : M.Domain} (hw : M.IsOmega ω)

/-- 背景成员归纳应用于「属于 Def 并类则满足相对化公式」。 -/
theoremₛ jpdef_reduct_mem_ind_l : Mem_ind_d ((jpdef_reduct_l Z P ρ hw)) := by
  intro d φ η step x
  let base : Env M (d + n) := ⟨Fin.addCases (fun i => (η.bound i).val) ρ.bound, ρ.free⟩
  let σ := base.push ω
  let p (i : Fin n) : Term (d + n + 2) := .bound (i.natAdd d).succ.succ
  let v : Fin (d + 1) → Term (d + n + 2) :=
    Fin.cases .newest (fun i => .bound (i.castAdd n).succ.succ)
  let g := jpdef_member_m P p (.bound 1) .newest
  let f := jpdef_class_rel_m P φ.code.erase p (.bound 1) v
  have cg : g.FreeClosed := jpdef_member_m_freeClosed P p _ _ (fun _ => rfl) rfl rfl
  have cf : f.FreeClosed := jpdef_class_rel_closed_l P _ φ.code.closed p _ v
    (fun _ => rfl) rfl (Fin.cases rfl (fun _ => rfl))
  let ψ : UnarySchema (d + n + 1) := ⟨closedₛ[⟨cg, cf⟩] .imp g f⟩
  have slots (a : M.Domain) (i : Fin n) : (p i).eval (σ.push a) = ρ.bound i := by
    change Fin.addCases (fun i => (η.bound i).val) ρ.bound (i.natAdd d) = ρ.bound i
    exact Fin.addCases_right i
  have read (a : M.Domain) : ψ.denote σ a ↔
      (Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a → Formula.satisfies (σ.push a) f) := by
    have guard : Formula.satisfies (σ.push a) g ↔ Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a :=
      jpdef_class_guard_l Z P ρ (σ.push a) p (.bound 1) .newest (slots a) rfl rfl
    simp only [ψ, schema_read, Formula.satisfies_imp_iff, guard]
  have truth (y : ((jpdef_reduct_l Z P ρ hw)).Domain) : Formula.satisfies (σ.push y.val) f ↔ φ.denote η y := by
    have coord (i : Fin d) : (v i.succ).eval (σ.push y.val) = (η.bound i).val := by
      change Fin.addCases (fun i => (η.bound i).val) ρ.bound (i.castAdd n) = (η.bound i).val
      exact Fin.addCases_left i
    exact (jpdef_class_rel_sat_l Z P ρ hw _ φ.code.closed (η.push y) (σ.push y.val) p (.bound 1) v
      (slots y.val) rfl rfl (Fin.cases rfl coord)).trans (UnarySchema.denote_iff φ η y).symm
  have ind : Mem_ind_d M := (KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2
  refine (truth x).mp ((read x.val).mp (ind ψ σ ?_ x.val) x.property)
  intro a ih
  apply (read a).mpr
  intro ha
  let z : ((jpdef_reduct_l Z P ρ hw)).Domain := ⟨a, ha⟩
  exact (truth z).mpr (step z (fun y hy =>
    (truth y).mp ((read y.val).mp (ih y.val hy) y.property)))

end YesMetaZFC.SetTheory.InnerModel
