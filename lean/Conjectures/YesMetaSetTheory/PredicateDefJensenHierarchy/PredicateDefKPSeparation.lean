import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefClass

/-! # 带谓词 Def 并类的有界分离 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)
section Reduct
variable {ω : M.Domain} (hw : M.IsOmega ω)

theoremₛ jpdef_reduct_separation_l {d} (φ : Delta0UnarySchema d)
    (η : Env ((jpdef_reduct_l Z P ρ hw)) d) (X : ((jpdef_reduct_l Z P ρ hw)).Domain) :
    ∃ Y : ((jpdef_reduct_l Z P ρ hw)).Domain, ∀ x, ((jpdef_reduct_l Z P ρ hw)).mem x Y ↔ ((jpdef_reduct_l Z P ρ hw)).mem x X ∧ φ.toUnarySchema.denote η x := by
  let θ := image_env_l (M := (jpdef_reduct_l Z P ρ hw)) (N := M) Subtype.val η
  obtain ⟨Y, sep⟩ := ZF.separation_exists_d Z φ.toUnarySchema θ X.val
  obtain_dep ⟨a, _, U, _, lim, xv, pv, hU, cut, _⟩ :=
    jpdef_rank_cut_zf_l Z P ρ hw [] X.val θ.bound
  have xU := (cut X.val).mpr ⟨xv, X.property⟩
  let ne : Nonempty {x : M.Domain // M.mem x U} := ⟨⟨X.val, xU⟩⟩
  let A := rt_model_l U ne
  let ξ : Env A (d + 1) :=
    ⟨Fin.cases ⟨X.val, xU⟩ (fun i => ⟨θ.bound i, (cut _).mpr ⟨pv i, (η.bound i).property⟩⟩),
      fun _ => ⟨X.val, xU⟩⟩
  let slots : Fin (d + 1) → Term (d + 2) :=
    Fin.cases .newest (fun i => .bound i.succ.succ)
  let f : Formula 1 (d + 2) :=
    .conj (.mem .newest (.bound 1)) (φ.code.erase.bind slots)
  have closed : f.FreeClosed := ⟨⟨rfl, rfl⟩,
    (Definitional.Formula.freeClosed_bind_iff_of_closed slots (Fin.cases rfl (fun _ => rfl))
      _).mpr φ.code.closed⟩
  have delta : f.IsDelta0 := .conj (.mem _ _) (φ.delta0.bind_l slots)
  have test (x : M.Domain) :
      Formula.satisfies ((image_env_l (M := A) (N := M) Subtype.val ξ).push x) f ↔
        M.mem x X.val ∧ φ.toUnarySchema.denote θ x := by
    simp only [f, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_bind]
    refine and_congr Iff.rfl (?_ : _ ↔ φ.toUnarySchema.denote θ x)
    exact (Formula.closed_env_l _ φ.code.closed
      (funext (Fin.cases rfl (fun _ => rfl)))).trans (UnarySchema.denote_iff φ.toUnarySchema θ x).symm
  obtain_dep ⟨b, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) lim.1
  obtain ⟨D, hD⟩ := jpdef_value_exists_l Z P ρ ω ob
  obtain_dep ⟨T, trace, step⟩ := jpdef_value_successor_zf_l Z P ρ hw succ hU hD
  have tr := jpdef_value_trans_induction_l Z P ρ hw hU
  have yd : M.mem Y D := by
    refine jpdef_delta_mem_l Z ne hw tr (fun x hx => ((trace x).mp hx).1) step f closed delta ξ ?_
    intro x
    exact (sep x).trans ⟨fun h => ⟨tr X.val xU x h.1, (test x).mpr h⟩,
      fun ⟨_, h⟩ => (test x).mp h⟩
  refine ⟨⟨Y, b, D, ob, hD, yd⟩, fun x => (sep x.val).trans (and_congr_right fun _ => ?_)⟩
  have truth := jpdef_reduct_delta_l Z P ρ hw φ.delta0 (η.push x)
  rw [image_env_push_l (M := (jpdef_reduct_l Z P ρ hw)) (N := M) Subtype.val η x] at truth
  simpa only [UnarySchema.denote_iff] using truth.symm

end Reduct

section Model
variable (wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω)

theoremₛ jpdef_model_separation_l {d} (φ : Delta0UnarySchema d)
    (η : Env ((jpdef_model_l Z P ρ wf hw)) d) (X : ((jpdef_model_l Z P ρ wf hw)).Domain) :
    ∃ Y : ((jpdef_model_l Z P ρ wf hw)).Domain, ∀ x, ((jpdef_model_l Z P ρ wf hw)).mem x Y ↔ ((jpdef_model_l Z P ρ wf hw)).mem x X ∧ φ.toUnarySchema.denote η x :=
  jpdef_reduct_separation_l Z P ρ hw φ η X

end Model

end YesMetaZFC.SetTheory.InnerModel
