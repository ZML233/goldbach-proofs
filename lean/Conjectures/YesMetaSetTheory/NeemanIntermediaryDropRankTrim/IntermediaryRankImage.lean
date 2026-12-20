import Conjectures.YesMetaSetTheory.NeemanIntermediaryDropRankTrim.IntermediaryOmegaBound
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.EmbeddingSetImage

/-! # 后继复制图保持 θ+ω 层

在模型内把 θ+ω 读作严格大于 θ 的最小极限序数。以有界公式沿复制图
传输此描述，然后对两边的实际秩层限制原图及其内部真值。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 有界的最小极限序数条件确定序数加 ω。 -/
private theoremₛ it_omega_add_characterization_l {ω θ α : M.Domain}
    (hw : M.IsOmega ω) (hθ : M.IsOrdinal θ) :
    M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α θ ω ↔ M.IsLimitOrdinal α ∧ M.mem θ α ∧
      ∀ δ, M.mem δ α → M.IsLimitOrdinal δ → M.mem θ δ → False := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have facts {β} (sum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) β θ ω) :
      M.IsLimitOrdinal β ∧ M.mem θ β ∧
      ∀ δ, M.mem δ β → M.IsLimitOrdinal δ → M.mem θ δ → False := by
    have lim := (ZF.ordinalAddition_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) hθ).limit_value (hw.isLimitOrdinal (ZF.modelsKP Z)) sum
    obtain_dep ⟨e, he, heω⟩ := hw.1.1
    have θβ := (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow sum).mpr
      (Or.inr ⟨e, heω, (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) he).mpr rfl⟩)
    refine ⟨lim, θβ, fun δ hδ limδ θδ => ?_⟩
    rcases (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow sum).mp hδ with δθ | ⟨n, hn, add⟩
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (limδ.1.transitive θ θδ δ δθ)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (ZF.oa_finite_bound_l Z (kp_pair_l (ZF.modelsKP Z)) hw limδ θδ hn add)
  refine ⟨facts, ?_⟩
  rintro ⟨limα, θα, least⟩
  obtain_dep ⟨β, sum, _⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) θ ow
  obtain ⟨limβ, θβ, first⟩ := facts sum
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) limα.1 limβ.1 with eq | αβ | βα
  · exact eq.symm ▸ sum
  · exact (first α αβ limα θα).elim
  · exact (least β βα limβ θβ).elim

/-- 复制图搬运同一个 ω 后继截点，包括目标内的全部可能中间极限序数。 -/
theoremₛ it_intermediary_omega_add_map_l
    {ω X R Y S c d j θ χ α β : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (oθ : M.IsOrdinal θ) (θχ : Rd_entry_d θ χ j) (αβ : Rd_entry_d α β j)
    (sum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α θ ω) :
    M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) β χ ω := by
  let φ : Formula 1 2 := .conj (KP.limit0_m .newest) <|
    .conj (.mem (.bound 1) .newest) <|
      Formula.forallMem .newest
        (.imp (KP.limit0_m .newest) (.imp (.mem (.bound 2) .newest) .falsum))
  have read a l :
      Formula.satisfies (⟨Fin.cases l (fun _ => a), fun _ => a⟩ : Env M 2) φ ↔
        M.IsLimitOrdinal l ∧ M.mem a l ∧ ∀ δ, M.mem δ l → M.IsLimitOrdinal δ → M.mem a δ → False := by
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_falsum_iff, KP.limit0_sat_l (ZF.modelsKP Z)]
    rfl
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx ty mx my map φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.conj (KP.limit0_delta_l _) (.conj (.mem _ _)
      (.forallMem _ (.imp (KP.limit0_delta_l _) (.imp (.mem _ _) .falsum)))))
    ⟨Fin.cases α (fun _ => θ), fun _ => θ⟩ ⟨Fin.cases β (fun _ => χ), fun _ => χ⟩
    (Fin.cases αβ (fun _ => θχ))
  have oχ := map.ordinal_l Z hw tx ty mx my θχ oθ
  exact (it_omega_add_characterization_l Z hw oχ).mpr
    ((read χ β).mp (moved.mp ((read θ α).mpr ((it_omega_add_characterization_l Z hw oθ).mp sum))))

/-- 同一张复制图给出标签、移过 ω 的截点、实际目标秩层和完整初等限制。 -/
theoremₛ it_intermediary_rank_image_l
    {ω K K' X R Y S c d j θ α A a Q : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (hα : M.mem α X) (hA : M.mem A X) (θA : M.mem θ A)
    (rank : Vr_d X α A) (sum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) α θ ω) (ma : Smem_d (kp_pair_l (ZF.modelsKP Z)) a A Q) :
    ∃ χ β B b T f, Rd_entry_d θ χ j ∧ Rd_entry_d α β j ∧ Rd_entry_d A B j ∧
      M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) β χ ω ∧ M.mem β Y ∧ M.mem B Y ∧ M.mem χ B ∧ Vr_d Y β B ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) b B T ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) f j A ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b A B f := by
  have tx := source.transitive
  have ty := target.transitive
  have hw := source.omega
  have oθ := (rank.ordinal_l hA).mem ((ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) (hw.isOrdinal (ZF.modelsKP Z)) sum).mpr
    (by
      obtain_dep ⟨e, he, heω⟩ := hw.1.1
      exact Or.inr ⟨e, heω, (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) he).mpr rfl⟩))
  obtain_dep ⟨χ, _, θχ⟩ := map.1.1.2.2 θ (tx A hA θ θA)
  obtain_dep ⟨β, hβ, αβ⟩ := map.1.1.2.2 α hα
  obtain_dep ⟨B, hB, AB⟩ := map.1.1.2.2 A hA
  have sum' := it_intermediary_omega_add_map_l Z hw tx ty mx my map oθ θχ αβ sum
  have rank' := (map.hierarchy_l Z hw tx ty mx my αβ AB).mp rank
  have χB := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx my θχ AB).mp θA
  obtain_dep ⟨b, T, mdl, mem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨χ, χB⟩
  have mb : Smem_d (kp_pair_l (ZF.modelsKP Z)) b B T := ⟨mdl, mem⟩
  have rel := ep_set_membership_l Z source target mx my map ma mb AB
  obtain_dep ⟨f, rest, elementary⟩ := ep_set_restriction_l Z source target mx my map ma.1 mb.1 AB rel
  exact ⟨χ, β, B, b, T, f, θχ, αβ, AB, sum', hβ, hB, χB, rank', mb, rest, elementary⟩

end YesMetaZFC.SetTheory.LargeCardinal
