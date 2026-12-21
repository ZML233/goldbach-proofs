import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeCapacity
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailCoordinates

/-! # Devlin V.4.2 的顶级基数给出壳坐标的实际生成元 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- κ 属于顶级时，截后的同一张导集图为各壳提供所需基数下界，并读出不可分辨坐标。 -/
theoremₛ sharp_devlin_derivative_coordinates_l (ZC : M.Models ZFC)
    {ω κ θ τ χ U F W c R B u₀ : M.Domain}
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
    (top : Rd_entry_d θ W F) (point : M.mem κ W)
    (param : M.MemberSubset B γ.val) (default : M.mem u₀ γ.val) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ T G d E H,
      (∀ x, M.mem x T ↔ M.mem x κ ∧ Sharp_gamma_zero_d I γ.val x) ∧
      SharpTailHistory_d I θ T G ∧
      (∀ i A, M.PairMember I i A G ↔ M.mem i θ ∧ ∃ V, M.PairMember I i V F ∧
        ∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x κ) ∧
      M.mem d C ∧ (∀ t, ¬ M.mem t d) ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      (∀ i y, Rd_entry_d i y E ↔ M.mem i θ ∧ Sharp_history_coordinate_d I ω c C d γ.val G i y) ∧
      (∀ x, M.mem x H ↔ ∃ i, Rd_entry_d i x E) ∧
      (∀ x, M.mem x H → M.mem x κ ∧ M.mem γ.val x) ∧
      Mc_shift_d I ω c C B u₀ H ∧ Mc_indiscernible_d I ω c C B u₀ H := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨T, G, base, restricted, card, read, capacity⟩ :=
    SharpTailHistory_d.derivative_capacity_l I Z history ord root top point
  have typed (x : M.Domain) : M.mem x T ↔ M.mem x κ ∧ Sharp_gamma_zero_d I γ.val x :=
    (base x).trans ⟨fun h => ⟨h.1, h.2.2⟩, fun h =>
      ⟨h.1, sharp_gamma_zero_above_l I Z h.2, h.2⟩⟩
  have baseCard (x : M.Domain) (hx : M.mem x T) : M.mem x κ ∧ M.IsCardinal I x :=
    let h := (typed x).mp hx
    ⟨h.1, h.2.1.1⟩
  have fixedBase (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val T) : e x = x :=
    let h := (typed x.val).mp hx
    fixedZero x h.1 h.2
  have large (i A : M.Domain) (iA : Rd_entry_d i A G) : M.CardinalLessOrEqual I κ A := by
    obtain ⟨_, H, _, bij, _⟩ := capacity i A iA
    exact ⟨H, bij.1⟩
  obtain ⟨d, E, H, dC, empty, bij, inc, coords, _, range, bounds, shifts, ind⟩ :=
    sharp_tail_history_coordinates_l ZC hw standard model card wκ layer height γ critical e elem moved
      fixedLower fixedBase baseCard restricted large param default
  exact ⟨T, G, d, E, H, typed, restricted, read, dC, empty, bij, inc, coords, range, bounds, shifts, ind⟩

end YesMetaZFC.SetTheory.InnerModel
