import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullExistence
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullUncollapse
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.StandardEmbedding

/-! # Devlin §4.2 的壳逆坍缩图

用背景 ZF 的逆关系构造从 Jensen 层到序数壳的实际集合图。
尾集收缩时，初段和小尾集中的基数逐点固定，继而整个小壳逐点固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 凝聚图的反向关系是实际的内部初等自嵌入，其像正好是该壳。 -/
theoremₛ sharp_uncollapse_smap_l (z : M.Models ZF) {ω c R X F : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (tr : M.TransitiveSet C)
    (sub : M.MemberSubset X C) (iso : Mc_iso_d X C F)
    {j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} (elem : Pe_d j)
    (graph : ∀ x, Rd_entry_d (j x).val x.val F) :
    let I := kp_pair_l (ZF.modelsKP z)
    ∃ G, M.IsSetBijectionFromTo I G C X ∧ Smap_d I ω c c C C G ∧
      ∀ x y, Rd_entry_d x y G ↔ Rd_entry_d y x F := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨G, inv, reverse⟩ := ZF.exists_inverseBijectionWithPairs z I (iso.bijection_l k)
  have inj : M.IsSetInjectionFromTo I G C C := ⟨inv.1.1.mono_target_l I sub, inv.1.2⟩
  have preserve {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ τ : Env ((rt_model_l C hn)) n)
      (same : ∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val G) :
      Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
    have environment : (image_env_l j ρ).bound = τ.bound := by
      funext i
      exact Subtype.ext (iso.injective _ _ _ (graph (ρ.bound i)) ((reverse _ _).mp (same i)))
    exact (elem φ closed ρ).trans
      (Formula.closed_env_l (ρ := image_env_l j ρ) (η := τ) φ closed environment)
  exact ⟨G, inv, smap_of_standard_elementary_l z hw standard model model tr tr inj preserve, reverse⟩

/-- 两个由同一序数初段和不同尾集生成的实际壳。大壳的逆坍缩固定小壳的每个元素。 -/
theoremₛ sharp_nested_hull_graph_l (ZC : M.Models ZFC) {ω κ c R U V : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (wκ : M.mem ω κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (a : ((rt_model_l C hn)).Domain) (ord : M.IsOrdinal a.val)
    (tail : M.MemberSubset U C) (nested : M.MemberSubset V U)
    (large : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ U)
    (dense : ∀ x, M.mem x V →
      M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x ∧
        ∃ A, M.MemberSubset A U ∧ M.MemberSubset A x ∧
          M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x A) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ X Y F G, SharpOrdinalHull_d hn a U X ∧ SharpOrdinalHull_d hn a V Y ∧
      M.MemberSubset Y X ∧ Mc_iso_d X C F ∧ M.IsSetBijectionFromTo I G C X ∧
      Smap_d I ω c c C C G ∧ (∀ x y, Rd_entry_d x y G ↔ Rd_entry_d y x F) ∧
      ∀ x, M.mem x Y → Rd_entry_d x x G := by
  let z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP z
  let K := ZF.models_kpi_l z
  let I := kp_pair_l k
  have tr := jh_value_transitive_l K layer
  obtain_dep ⟨X, hu⟩ := sharp_ordinal_hull_exists_l z hw standard card.1 layer a tail
  obtain_dep ⟨Y, hv⟩ := sharp_ordinal_hull_exists_l z hw standard card.1 layer a
    (fun x hx => tail x (nested x hx))
  obtain ⟨f, hf⟩ := large
  obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection z I hu.tail
  obtain_dep ⟨F, iso, j, elem, graph⟩ := sharp_hull_uncollapse_l ZC hw card wκ layer height
    hu.nonempty hn hu.subset hu.elementary_l (ZF.exists_compositionInjection z I hf hg)
  obtain_dep ⟨G, inv, map, reverse⟩ := sharp_uncollapse_smap_l z hw standard model tr hu.subset iso elem graph
  have fixedLow (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val a.val) : j x = x :=
    sharp_uncollapse_fixed_l K tr iso graph ord.transitive hu.lower x hx
  have fixedTail (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val V) : j x = x := by
    obtain_dep ⟨cx, A, AU, Ax, size⟩ := dense x.val hx
    exact sharp_uncollapse_cardinal_l z tr iso graph x cx (hu.tail _ (nested _ hx))
      (fun y hy => hu.tail y (AU y hy)) Ax size
  refine ⟨X, Y, F, G, hu, hv, hv.mono_l hu (fun _ hx => hx) nested, iso, inv, map, reverse, ?_⟩
  intro x hx
  let y : ((rt_model_l C hn)).Domain := ⟨x, hv.subset x hx⟩
  have equation := graph y
  rw [hv.fixed_l elem fixedLow fixedTail y hx] at equation
  exact (reverse x x).mpr equation

end YesMetaZFC.SetTheory.InnerModel
