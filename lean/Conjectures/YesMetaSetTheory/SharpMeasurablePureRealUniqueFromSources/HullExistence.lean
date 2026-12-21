import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullRange

/-! # Devlin §4.2 的两段参数壳确实存在

先在背景模型中构造公式取值图，取其值域。标准 ω 保证每个内部值都能
由原语言中的标准有限图式读出。Jensen 序给出唯一见证，复合图式把
见证所用的壳内参数换成初段与尾集中的有限种子。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 非空 Jensen 层上的规范序数壳。空尾集和空序数初段也适用。 -/
theoremₛ sharp_ordinal_hull_exists_l (z : M.Models ZF) {ω α U : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ord : M.IsOrdinal α)
    (layer : Jh_value_d α C) (a : ((rt_model_l C hn)).Domain) (tail : M.MemberSubset U C) :
    ∃ X, SharpOrdinalHull_d hn a U X := by
  let k := ZF.modelsKP z
  let K := ZF.models_kpi_l z
  let I := kp_pair_l k
  let tr := jh_value_transitive_l K layer
  have ext := rt_model_ext_l z.1 tr hn
  have existsPoint : ∃ y, M.mem y C := hn.elim fun q => ⟨q.val, q.property⟩
  obtain_dep ⟨d, empty, hd⟩ := KP.mem_minimal_exists_d k existsPoint
  let base : ((rt_model_l C hn)).Domain := ⟨d, empty⟩
  have emptySet (x : M.Domain) : ¬ M.mem x d := fun hx => hd x (tr d empty x hx) hx
  let cut := a.val
  obtainₛ B, hB := ⟪cut ∪ U⟫
  have subB (x : M.Domain) (hx : M.mem x B) : M.mem x C :=
    ((hB x).mp hx).elim (tr a.val a.property x) (tail x)
  obtain_dep ⟨c, R, source, sourceRead⟩ := smdl_membership_l I z (X := C) ⟨d, empty⟩
  have memModel : Smem_d I c C R := ⟨source, sourceRead⟩
  obtain_dep ⟨A, T, S, D, f, flat⟩ := et_flat_exists_l I z hw c empty subB
  obtain_dep ⟨X, range⟩ := ZF.exists_range_of_setFunction z I flat.graph.1 flat.graph.2.1
  have read (x : ((rt_model_l C hn)).Domain) :
      M.mem x.val X ↔ SharpDefinableFrom_d (fun y : ((rt_model_l C hn)).Domain => M.mem y.val B) x := by
    refine (range x.val).trans ⟨?_, ?_⟩
    · rintro ⟨t, entry⟩
      exact sharp_definable_of_flat_l z hw standard memModel tr base emptySet flat x entry
    · exact sharp_flat_of_definable_l z hw memModel flat x
  have seed (x : M.Domain) (hx : M.mem x B) : M.mem x X :=
    (read ⟨x, subB x hx⟩).mpr (sharp_seed_definable_l ext hx)
  have nonempty : M.mem base.val X := (read base).mpr
    ⟨0, Fin.elim0, sharp_empty_schema_m, fun i => Fin.elim0 i, fun x =>
      sharp_empty_schema_l z.1 tr hn base emptySet _ x⟩
  refine ⟨X, ⟨⟨⟨base.val, nonempty⟩⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain_dep ⟨t, ht⟩ := (range x).mp hx
    exact flat.graph.output_mem_of_pairMember ht
  · exact fun x hx => seed x ((hB x).mpr (Or.inl hx))
  · exact fun x hx => seed x ((hB x).mpr (Or.inr hx))
  · intro n φ ρ params existsWitness
    obtain_dep ⟨x, yes, ψ, unique⟩ := sharp_jensen_least_l K ord layer hn φ ρ existsWitness
    exact ⟨x, (read x).mpr (sharp_definable_comp_l ψ ρ x (fun i => (read (ρ.bound i)).mp (params i)) unique), yes⟩
  · intro x
    refine (read x).trans ?_
    have seeds : (fun y : ((rt_model_l C hn)).Domain => M.mem y.val B) =
        (fun y => M.mem y.val a.val ∨ M.mem y.val U) :=
      funext fun y => propext (hB y.val)
    rw [seeds]
    exact sharp_definable_blocks_l _ _ x

end YesMetaZFC.SetTheory.InnerModel
