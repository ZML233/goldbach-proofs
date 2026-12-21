import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeHull
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.TailReal

/-! # Devlin 导集容量所生成的实际公式实数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 原图顶行包含 κ 时，从它生成的同一坐标集读取公式实数。每个实际 ω 长
    尾片读取同一实数，坐标图逐行读取截后的导集图。 -/
theoremₛ sharp_devlin_derivative_pure_real_l (ZC : M.Models ZFC)
    {ω κ θ τ χ U F W c R : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (wκ : M.mem ω κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (γ : ((rt_model_l C hn)).Domain) (critical : M.IsOrdinal γ.val)
    (e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain) (elem : Pe_d e)
    (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedZero : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val κ →
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x.val → e x = x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) τ U F)
    (ord : M.IsOrdinal χ)
    (root : ∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ.val x ∧
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x)
    (top : Rd_entry_d θ W F) (point : M.mem κ W) (lim : M.IsLimitOrdinal θ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ T G d E H D,
      (∀ x, M.mem x T ↔ M.mem x κ ∧ Sharp_gamma_zero_d I γ.val x) ∧
      SharpTailHistory_d I θ T G ∧
      (∀ i A, M.PairMember I i A G ↔ M.mem i θ ∧ ∃ V, M.PairMember I i V F ∧
        ∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x κ) ∧
      M.mem d C ∧ (∀ x, ¬ M.mem x d) ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      (∀ i y, Rd_entry_d i y E ↔ M.mem i θ ∧ Sharp_history_coordinate_d I ω c C d γ.val G i y) ∧
      (∀ x, M.mem x H ↔ ∃ i, Rd_entry_d i x E) ∧
      (∀ x, M.mem x H → M.mem x κ ∧ M.mem γ.val x) ∧
      Mc_shift_d I ω c C d d H ∧ Mc_indiscernible_d I ω c C d d H ∧
      Sharp_pure_real_d I ω C R H D ∧
      ∀ a, M.mem a θ → ∃ L w, M.MemberSubset L H ∧ M.IsSetFunctionFromTo I w ω L ∧
        M.IsIncreasingOrdinalSequence I w ω ∧ (∀ x, M.mem x L ↔ ∃ i, Rd_entry_d i x w) ∧
        (∀ i x, Rd_entry_d i x w ↔ M.mem i ω ∧
          ∃ v, M.IsOrdinalAddition I v a i ∧ Rd_entry_d v x E) ∧
        Sharp_pure_real_d I ω C R L D := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain ⟨zero, empty, zω⟩ := hw.1.1
  have nz : ∃ x, M.mem x γ.val := by
    apply Classical.byContradiction
    intro no
    let ρ : Env (rt_model_l C hn) 1 := ⟨fun _ => γ, fun _ => γ⟩
    let φ : Formula 1 1 := Formula.isEmpty .newest
    have closed : φ.FreeClosed := Formula.isEmpty_freeClosed _ rfl
    have start : Formula.satisfies ρ φ := (Formula.satisfies_isEmpty_iff ρ .newest).mpr
      (fun x hx => no ⟨x.val, hx⟩)
    have finish := (elem φ closed ρ).mp start
    exact ((Formula.satisfies_isEmpty_iff (image_env_l e ρ) .newest).mp finish) γ moved
  have low := critical.empty_mem_of_nonempty k nz empty
  obtain ⟨T, G, d, E, H, typed, restricted, read, dC, dEmpty, bij, inc, coords, range,
      bounds, shifts, ind⟩ :=
    sharp_devlin_derivative_coordinates_l ZC (B := zero) (u₀ := zero)
      hw standard model wκ layer height γ critical e elem moved fixedLower fixedZero
      history ord root top point (fun x hx => (empty x hx).elim) low
  have same : d = zero := Z.1.eq_of_same_members d zero
    (fun x => ⟨fun hx => (dEmpty x hx).elim, fun hx => (empty x hx).elim⟩)
  subst d
  have card := ((root κ).mp ((history.read θ W top κ).mp point).1).2.2.1.1
  have sub : M.MemberSubset H C := fun x hx =>
    (height x (card.1.mem (bounds x hx).1)).mpr (bounds x hx).1
  obtain ⟨D, real⟩ := sharp_pure_real_exists_l Z ω C R H
  refine ⟨T, G, zero, E, H, D, typed, restricted, read, dC, dEmpty, bij, inc, coords,
    range, bounds, shifts, ind, real, ?_⟩
  intro a ha
  obtain ⟨L, w, inside, wL, increasing, ran, readW⟩ :=
    sharp_coordinate_omega_window_l Z hw lim ha bij.1.1 inc
  exact ⟨L, w, inside, wL, increasing, ran, readW,
    real.window_l Z hw model.1 sub dC ind inside wL increasing⟩

end YesMetaZFC.SetTheory.InnerModel
