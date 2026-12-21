import Conjectures.YesMetaSetTheory.RelativeRealSeedCollapseJensenLayers.NamedSeedLayer

/-! # 实数种子的坍塌与相对层的对应 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Relative Descriptive
universe u
variable {M : Structure.{u}}

/-- 实际项商的取值覆盖原实数时，固定整个原种子，并把坍塌识别为
    原 L(ℝ) 中自身高度处的 Jensen 层。相关层号上的层也沿同一张图对应。 -/
theoremₛ er_real_relative_layer_l (z : M.Models ZF) {ω B S C X k f β : M.Domain}
    (seed : Lr_seed_d z ω B S) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    (ωX : M.mem ω X) (BX : M.mem B X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zC : (rt_model_l C nc).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (space : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨ω, ωX⟩ : (rt_model_l X nx).Domain) ⟨B, BX⟩)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
        (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (standard : Omega_std_d ω)
    (range : ∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ i, Rd_entry_d i x f)
    (terms : ∀ x, M.mem x B → ∃ i, Rd_entry_d i x f)
    (oβ : M.IsOrdinal β) (cut : ∀ x, M.mem x β ↔ M.mem x X ∧ M.IsOrdinal x)
    (layer : Ja_value_d S β X) :
    Rd_entry_d S S k ∧ (∀ x, M.mem x S → Rd_entry_d x x k) ∧
      ∃ α, M.IsOrdinal α ∧ (∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x) ∧
        Ja_value_d S α C ∧ (∀ x, M.mem x C → Lr_d z x) ∧
          ∀ a b, M.IsOrdinal a → Rd_entry_d a b k →
            M.IsOrdinal b ∧ ∃ P Q, Ja_value_d S a P ∧ Ja_value_d S b Q ∧ Rd_entry_d P Q k := by
  have realFn (x : M.Domain) (hx : M.mem x B) : Fn0_d ω ω x :=
    fn0_of_function_l (ZF.modelsKP z) ((seed.1.2 x).mp hx)
  have fixed := er_real_seed_l z seed.2 seed.1.1 realFn trX trC ωX BX zX space kf km elem standard
    (fun x hx => (range x).mpr (terms x hx))
  obtain_dep ⟨α, oa, read, lev, graph⟩ := er_relative_levels_l z trC trX zC zX kf.1 elem fixed.1 oβ cut layer
  exact ⟨fixed.1, fixed.2, α, oa, read, lev,
    fun x hx => (lr_iff_l z seed x).mpr ⟨α, C, ⟨oa, lev⟩, hx⟩, graph⟩

end YesMetaZFC.SetTheory.Internal
