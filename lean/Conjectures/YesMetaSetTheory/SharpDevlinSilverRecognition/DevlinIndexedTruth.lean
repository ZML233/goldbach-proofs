import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenGenerators

/-! # 同一凝聚实数对原全类坐标的真值比较 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ₀ κ₁ : M.Domain}

/-- The two actual full (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) realizations of one pure real give the same truth on any
    finite ordinal index tuple. Sorting inside one actual stage retains repeats and
    original positions through the common substitution. -/
theoremₛ sharp_devlin_indexed_truth_l
    {source₀ : Sharp_remarkable_source_m ZC ω κ₀} {source₁ : Sharp_remarkable_source_m ZC ω κ₁}
    (left : Sharp_remarkable_l_shift_m ZC source₀) (right : Sharp_remarkable_l_shift_m ZC source₁)
    (sameReal : source₀.real = source₁.real) {n : Nat} (indices : Fin n → ({i : M.Domain // M.IsOrdinal i}))
    (φ : Formula 1 n) (closed : φ.FreeClosed) (z : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) :
    Formula.satisfies (⟨left.generator ∘ indices, fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n) φ ↔
      Formula.satisfies (⟨right.generator ∘ indices, fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n) φ := by
  let xs (i : Fin n) : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := ⟨(indices i).val, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (indices i).property⟩
  obtain_dep ⟨a, inside⟩ := sharp_remarkable_stage_finite_cover_l left.stages xs
  let stage := left.stages a
  have height := jh_uncountable_cardinal_height_l ZC source₀.omega a.property.1 a.property.2 stage.layer
  let within (i : Fin n) : {x : M.Domain // M.mem x a.val} :=
    ⟨(indices i).val, (height _).mpr ⟨inside i, (indices i).property⟩⟩
  obtain ⟨support, ordered, cover⟩ := wt_ordinal_sort_l (ZFC.models_zf_l ZC).1 a.property.1.1 (List.ofFn within)
  let names (i : Fin support.length) : ({i : M.Domain // M.IsOrdinal i}) :=
    ⟨(support.get i).val, a.property.1.1.mem (support.get i).property⟩
  have position (i : Fin n) : ∃ j, names j = indices i := by
    obtain ⟨j, row⟩ := List.mem_iff_get.mp
      ((cover (within i)).mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have sameValue : (support.get j).val = (within i).val :=
      congrArg (fun p : {x : M.Domain // M.mem x a.val} => p.val) row
    exact ⟨j, Subtype.ext sameValue⟩
  obtain ⟨slot, readSlot⟩ := wt_collect_l position
  have grows (i j : Fin support.length) (ij : i < j) : M.mem (names i).val (names j).val :=
    (List.pairwise_iff_getElem.mp ordered) i.val j.val i.isLt j.isLt ij
  let args (i : Fin n) : Term support.length := .bound (slot i)
  let ψ : Formula 1 support.length := φ.bind args
  have hψ : ψ.FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed args (fun _ => rfl) φ).mpr closed
  have read (g : ({i : M.Domain // M.IsOrdinal i}) → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) :
      Formula.satisfies (⟨g ∘ names, fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) support.length) ψ ↔
        Formula.satisfies (⟨g ∘ indices, fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n) φ :=
    (Formula.satisfies_bind _ args φ).trans
      (Formula.closed_env_l φ closed (funext fun i => congrArg g (readSlot i)))
  have leftTruth := (left.truth (source_core_l ψ) (source_core_closed_l ψ hψ) names grows z).trans
    (source_core_sat_l ψ (⟨left.generator ∘ names, fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) support.length))
  have rightTruth := (right.truth (source_core_l ψ) (source_core_closed_l ψ hψ) names grows z).trans
    (source_core_sat_l ψ (⟨right.generator ∘ names, fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) support.length))
  rw [sameReal] at leftTruth
  exact (read left.generator).symm.trans (leftTruth.symm.trans (rightTruth.trans (read right.generator)))

end YesMetaZFC.SetTheory.InnerModel
