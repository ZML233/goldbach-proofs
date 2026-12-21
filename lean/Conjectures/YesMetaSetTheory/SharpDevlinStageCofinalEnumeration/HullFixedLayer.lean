import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.HullEarlierJensen
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax

/-! # 固定的传递层继承初等自嵌入 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 自嵌入固定一个传递子层时，在其全部成员上的限制仍然初等。
    真值由同一原公式的量词相对化给出。 -/
theoremₛ sharp_fixed_layer_elementary_l (trC : M.TransitiveSet C)
    (D : ((rt_model_l C hn)).Domain) (trD : M.TransitiveSet D.val) (nd : Nonempty {x // M.mem x D.val})
    {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} (elem : Pe_d e) (fixed : e D = D) :
    ∃ j : (rt_model_l D.val nd).Domain → (rt_model_l D.val nd).Domain,
      Pe_d j ∧ ∀ x, (j x).val = (e ⟨x.val, trC D.val D.property x.val x.property⟩).val := by
  let S := rt_model_l D.val nd
  let lift (x : S.Domain) : ((rt_model_l C hn)).Domain := ⟨x.val, trC D.val D.property x.val x.property⟩
  have live (x : S.Domain) : M.mem (e (lift x)).val D.val := by
    let ρ : Env ((rt_model_l C hn)) 2 := ⟨Fin.cases (lift x) (fun _ => D), fun _ => D⟩
    let φ : Formula 1 2 := .mem .newest (.bound 1)
    have xy : Formula.satisfies ρ φ := (Formula.satisfies_mem_iff ρ .newest (.bound 1)).mpr x.property
    have result : ((rt_model_l C hn)).mem (e (lift x)) (e D) :=
      (Formula.satisfies_mem_iff (image_env_l e ρ) .newest (.bound 1)).mp ((elem φ ⟨rfl, rfl⟩ ρ).mp xy)
    rw [fixed] at result
    exact result
  let j (x : S.Domain) : S.Domain := ⟨(e (lift x)).val, live x⟩
  have tr : ((rt_model_l C hn)).TransitiveSet D := fun a ha b hb => trD a.val ha b.val hb
  have nv : Nonempty {x : ((rt_model_l C hn)).Domain // ((rt_model_l C hn)).mem x D} :=
    nd.elim fun x => ⟨⟨lift x, x.property⟩⟩
  let A := rt_model_l (M := (rt_model_l C hn)) D nv
  let pack (x : S.Domain) : A.Domain := ⟨lift x, x.property⟩
  have onto : Function.Surjective pack := by
    intro y
    exact ⟨⟨y.val.val, y.property⟩, Subtype.ext (Subtype.ext rfl)⟩
  have mem (x y : S.Domain) : S.mem x y ↔ A.mem (pack x) (pack y) := Iff.rfl
  refine ⟨j, ?_, fun _ => rfl⟩
  intro n φ closed ρ
  let rel := lr_rel_m φ (.newest : Term (n + 1)) (fun i => .bound i.succ)
  have cl : rel.FreeClosed := lr_rel_closed_l φ closed _ _ rfl (fun _ => rfl)
  have read (η : Env S n) : Formula.satisfies η φ ↔
      Formula.satisfies ((image_env_l lift η).push D) rel :=
    (formula_image_l pack onto mem φ η).trans
      (sc_relative_sat_l tr nv φ closed (image_env_l pack η) ((image_env_l lift η).push D)
        .newest (fun i => .bound i.succ) rfl (fun _ => rfl)).symm
  let η := (image_env_l lift ρ).push D
  have same : (image_env_l e η).bound = ((image_env_l lift (image_env_l j ρ)).push D).bound :=
    funext (Fin.cases fixed (fun _ => Subtype.ext rfl))
  exact (read ρ).trans ((elem rel cl η).trans
    ((Formula.closed_env_l rel cl same).trans (read (image_env_l j ρ)).symm))

end YesMetaZFC.SetTheory.InnerModel
