import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderConeMaps

/-! # 无界顶临界点对全长相容锥的约束

若同一根点在全部集合极限中的入腿像相容，则它们共享一个固定序数值。
每个锥的较晚临界点也映到此值。临界点以下的逐点固定性与入腿单射性
因此给出这个较晚临界点的统一上界。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u v
variable {M : Structure.{u}}

/-- 单射图的临界点像不能落在原临界点以下。 -/
theoremₛ Wd_crit_d.image_not_below_l
    {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {X Y f κ ν : M.Domain}
    (critical : Wd_crit_d I X f κ ν)
    (graph : M.IsSetInjectionFromTo I f X Y) : ¬ M.mem ν κ := by
  intro below
  exact critical.moved (graph.2 κ ν ν critical.image (critical.fixed ν below))

variable (Z : M.Models ZF)

/-- 实际锥对的根入腿若相容，则任意一个根像给出全部较晚临界点的上界。
两条腿和它们的临界点证书由 `cone_pair_l` 生产。 -/
theoremₛ nd_cone_pair_family_bound_l
    {ι : Type v} (anchor : ι)
    (G P N ν i κ X f g : ι → M.Domain) (i₀ a₀ X₀ : M.Domain)
    (pairs : ∀ t, Nd_cone_pair_d Z (G t) (P t) (N t) (ν t)
      i₀ a₀ X₀ (i t) (κ t) (X t) (f t) (g t))
    (compatible : ∀ s t x y z,
      Rd_entry_d x y (f s) → Rd_entry_d x z (f t) → y = z) :
    ∀ t, ¬ M.mem (ν anchor) (κ t) := by
  intro t below
  have image : ν t = ν anchor := compatible t anchor a₀ (ν t) (ν anchor)
    (pairs t).left_critical.image (pairs anchor).left_critical.image
  apply (pairs t).right_critical.image_not_below_l (pairs t).right_function
  exact image.symm ▸ below

/-- 当各集合极限中选出的较晚临界点在全部背景序数中无界时，根入腿
的图族无法逐点相容。此结论针对同一根点的全长规范入腿拼接。 -/
theoremₛ nd_unbounded_cone_pair_family_obstruction_l
    {ι : Type v} (anchor : ι)
    (G P N ν i κ X f g : ι → M.Domain) (i₀ a₀ X₀ : M.Domain)
    (pairs : ∀ t, Nd_cone_pair_d Z (G t) (P t) (N t) (ν t)
      i₀ a₀ X₀ (i t) (κ t) (X t) (f t) (g t))
    (unbounded : ∀ δ, M.IsOrdinal δ → ∃ t, M.mem δ (κ t)) :
    ¬ (∀ s t x y z,
      Rd_entry_d x y (f s) → Rd_entry_d x z (f t) → y = z) := by
  intro compatible
  obtain ⟨t, below⟩ := unbounded (ν anchor) (pairs anchor).left_critical.ordinal_image
  exact nd_cone_pair_family_bound_l Z anchor G P N ν i κ X f g i₀ a₀ X₀ pairs compatible t below

end YesMetaZFC.SetTheory.LargeCardinal
