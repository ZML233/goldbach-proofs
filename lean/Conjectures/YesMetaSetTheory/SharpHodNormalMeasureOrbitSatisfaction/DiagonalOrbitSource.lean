import Conjectures.YesMetaSetTheory.SharpHodClosedOrbitCriticalReal.ClosedOrbitRestriction
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.DiagonalOrbitBound

/-! # 正规超幂对角为 HOD 提供的轨道图迹

原对角的一阶定义在对象模型中递归出轨道，给出实际的序数界。原有界商在相应秩层上
提供常值对角的集合图，读出 HOD 的两个坐标之间的精确图迹。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hZFC : M.Models ZFC)

/-- 原正规对角生成严格界住同一个序数轨道的秩层及该层上的实际 HOD 图迹。 -/
theorem hod_normal_diagonal_bounded_orbit_graph_l (ZN : N.Models ZF)
    {ω κ U : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U)
    (f : M.Domain → N.Domain) (elem : Pe_d f)
    (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ q x, M.mem x (i q) ↔ ∃ r, N.mem r q ∧ i r = x)
    (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra a (i (f a))) :
    HodBoundedOrbitGraph_d (ZFC.models_zf_l hZFC) κ (i ∘ f) := by
  let d : M.Domain → M.Domain := i ∘ f
  let s : Nat → M.Domain := Nat.rec κ (fun _ a => d a)
  have ordImage (a : M.Domain) (ha : M.IsOrdinal a) : M.IsOrdinal (d a) := by
    let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    let KN := ZF.modelsKP ZN
    have hfa : N.IsOrdinal (f a) :=
      (KP.ord0_sat_l KN (image_env_l f ρ) .newest).mp
        ((elem (KP.ord0_m .newest) (KP.ord0_m_freeClosed .newest rfl) ρ).mp
          ((KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) ρ .newest).mpr ha))
    exact (KP.kp_ord_image_l KN (ZF.modelsKP (ZFC.models_zf_l hZFC)) i inj full (a := f a)).mp hfa
  have ord (n : Nat) : M.IsOrdinal (s n) := by
    induction n with
    | zero => exact hκ
    | succ n ih => exact ordImage (s n) ih
  obtain ⟨β, oβ, upper⟩ := nu_diagonal_orbit_bound_l hZFC measure.ultra hw wκ
    measure.complete d values s ord (fun _ => rfl)
  obtain ⟨B, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) oβ
  obtain ⟨_, T, _, edges⟩ := nu_diagonal_set_graph_l hZFC measure.ultra hw wκ
    measure.complete B d values
  refine ⟨β, B, rank, upper, T, ?_⟩
  intro x y hx _ _ _
  exact (edges x y).trans (and_iff_right hx)

end YesMetaZFC.SetTheory.InnerModel
