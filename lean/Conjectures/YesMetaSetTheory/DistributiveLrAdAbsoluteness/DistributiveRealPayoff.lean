import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import Conjectures.YesMetaSetTheory.DistributiveLrAdAbsoluteness.PayoffTransport

/-! # 可数分配扩张的实数载体与收益回拉 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Model.Forcing.Internal
universe u

variable {M : Structure.{u}} {P R z : M.Domain} {G : M.Domain → Prop}
variable (O : Cond_order_d M P R z) (hM : M.Models ZF) (generic : Generic_d M P R z G)

/-- 可数分配性使地模型的实数空间和传递种子的检查像成为扩张的规范种子。 -/
theoremₛ distributive_lr_seed_image_l {ω B S p : M.Domain}
    (seed : Lr_seed_d hM ω B S) (dist : Distributive_d (M := M) P R z ω) (hp : G p)
    (e : M.Domain → ((extension_l M hM P R z G)).Domain) (ei : Function.Injective e)
    (ef : ∀ x y, ((extension_l M hM P R z G)).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (checks : ∀ x t, Check_d M p x t → Qval_d M P R z G t (e x)) :
    Lr_seed_d (preserves_zf_l O hM generic) (e ω) (e B) (e S) := by
  refine ⟨⟨image_omega_kp_l e ei ef hM (ZF.modelsKP (preserves_zf_l O hM generic)) seed.1.1,fun f => ⟨?_,?_⟩⟩,
    Tc_d.image_l (ZF.models_kpi_l hM) (ZF.models_kpi_l (preserves_zf_l O hM generic)) e ei ef seed.2⟩
  · intro hf
    obtain ⟨f₀,hf₀,rfl⟩ := (ef B f).mp hf
    exact image_function_l (hEN := ((preserves_zf_l O hM generic)).1) (hPN := KP.exists_pair (ZF.modelsKP (preserves_zf_l O hM generic))) e ei ef ((seed.1.2 f₀).mp hf₀)
  · intro hf
    obtain ⟨f₀,hf₀,rfl⟩ := no_new_functions_l O hM generic dist hp e checks ef hf
    exact (ef B (e f₀)).mpr ⟨f₀,(seed.1.2 f₀).mpr hf₀,rfl⟩

/-- 扩张中以上述实数载体、一个实参数及一个序数代码呈示的收益，已经在地模型
    的 `L(ℝ)` 中以相同参数呈示。实参数、代码和收益均由同一检查嵌入识别。 -/
theoremₛ distributive_jp_ground_l {ω B S p : M.Domain}
    (seed : Lr_seed_d hM ω B S) (dist : Distributive_d (M := M) P R z ω) (hp : G p) :
    ∃ e : M.Domain → ((extension_l M hM P R z G)).Domain,
      (∀ x t, Check_d M p x t → Qval_d M P R z G t (e x)) ∧
      (∀ x y, ((extension_l M hM P R z G)).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) ∧ Function.Injective e ∧
      Lr_seed_d (preserves_zf_l O hM generic) (e ω) (e B) (e S) ∧
      ∀ (φ : Formula 1 4), φ.FreeClosed →
        ∀ {a c A : ((extension_l M hM P R z G)).Domain}, ((extension_l M hM P R z G)).mem a (e B) → Jp_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O hM generic))) φ (e S) (e B) a c A →
          ∃ a₀ c₀ A₀ : M.Domain, M.mem a₀ B ∧ Lr_d hM A₀ ∧ Jp_d (kp_pair_l (ZF.modelsKP hM)) φ S B a₀ c₀ A₀ ∧
            e a₀ = a ∧ e c₀ = c ∧ e A₀ = A := by
  obtain ⟨e,checks,ef,ei,ordinals⟩ := check_map_ordinals_l O hM generic hp
  have seedE := distributive_lr_seed_image_l O hM generic seed dist hp e ei ef checks
  refine ⟨e,checks,ef,ei,seedE,?_⟩
  intro φ closed a c A real present
  obtain ⟨a₀,ha₀,rfl⟩ := (ef B a).mp real
  obtain ⟨c₀,_,rfl⟩ := (ordinals c).mp (present.ordinal_l (preserves_zf_l O hM generic))
  have identity (x y : ((extension_l M hM P R z G)).Domain) : ((extension_l M hM P R z G)).mem y (id x) ↔ ∃ x₀, ((extension_l M hM P R z G)).mem x₀ x ∧ id x₀ = y :=
    ⟨fun hy => ⟨y,hy,rfl⟩,fun ⟨x₀,hx₀,eq⟩ => eq ▸ hx₀⟩
  obtain ⟨A₀,constructible,encoded,lift⟩ := jp_common_real_payoff_l (preserves_zf_l O hM generic) hM (preserves_zf_l O hM generic) id
    (fun _ _ eq => eq) identity e ei ef closed seedE seed rfl rfl rfl ha₀ present
  exact ⟨a₀,c₀,A₀,ha₀,constructible,encoded,rfl,rfl,lift⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
