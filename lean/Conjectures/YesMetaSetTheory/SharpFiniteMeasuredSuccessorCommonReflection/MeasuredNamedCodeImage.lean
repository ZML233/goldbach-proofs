import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedWindow
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.RelativeSharpCodeImage

/-! # 原正规窗口的完整内部相对实数码 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u

variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
private set_predicate Sharp_measured_code_payload_d / sharp_measured_code_payload_m
    (ω κ c X R zero a H E D) in M using J, ext :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isOrdinal_iff(κ) ∧ ω ∈ κ ∧
    H ⊆ κ ∧ H ⊆ X ∧ Formula.satisfies_isEmpty_iff(zero) ∧ a ∈ X ∧ Smem_d(c,X,R) ∧
    Formula.satisfies_isFunctionFromTo_iff(E,κ,H) ∧
    Formula.satisfies_isIncreasingOrdinalSequence_iff(E,κ) ∧
    mc_indiscernible_sat_l(ω,c,X,zero,a,H) ∧
    (∀ v, v ∈ D ↔ v ∈ ω ∧ sharp_relative_bit_sat_l(ω,c,X,zero,a,H,zero,v))⟫

variable (C : M.Models ZFC)

/-- 同一次常值对角的目标层保留原不可分辨性和整个实数。 -/
theoremₛ Sharp_relative_measured_window_m.code_image_l {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
    (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source) (above : M.mem ω κ) :
    Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (window.image source.c) (window.image source.X) (window.image source.R) ∧
    Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω (window.image source.c) (window.image source.X) source.B a
      (window.image source.H) ∧
    Sharp_relative_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω (window.image source.c) (window.image source.X) source.B a
      (window.image source.H) source.B source.D := by
  let Q := nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) source.measure.ultra.1 (ZFC.models_zf_l C)
  let W : Q.Models ZF := ZFC.models_zf_l (nu_models_zfc_l C source.measure.ultra)
  let IQ := kp_pair_l (ZF.modelsKP W)
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1
  obtain ⟨i, j, elem, inj, full, _, _, _, diagonal, _⟩ :=
    nu_normal_collapsed_diagonal_read_l C source.measure.ultra source.omega above source.limit.1
      source.measure.nonprincipal source.measure.complete source.measure.normal rank
  have value (x : M.Domain) : i (j x) = window.image x :=
    Nu_diagonal_value_d.unique_l (diagonal x) (window.diagonal x)
  have hHκ := (source.cofinal_l (ZFC.models_zf_l C)).2.1
  have hHX : M.MemberSubset source.H source.X := fun x hx => ((source.height x).mp (hHκ x hx)).1
  let ρ : Env M 10 := ⟨fun k => [ω, κ, source.c, source.X, source.R, source.B, a,
    source.H, source.E, source.D].get k, fun _ => a⟩
  let η : Env Q 10 := image_env_l j ρ
  let χ : Formula 1 10 := sharp_measured_code_payload_m
    .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have closed : χ.FreeClosed :=
    sharp_measured_code_payload_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have sat : Formula.satisfies ρ χ ↔
      Sharp_measured_code_payload_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ source.c source.X source.R source.B a source.H source.E source.D :=
    sharp_measured_code_payload_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C).1 ρ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have satQ : Formula.satisfies η χ ↔
      Sharp_measured_code_payload_d IQ (j ω) (j κ) (j source.c) (j source.X) (j source.R) (j source.B)
        (j a) (j source.H) (j source.E) (j source.D) :=
    sharp_measured_code_payload_sat_l IQ W.1 η .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  obtain ⟨hwQ, ordQ, aboveQ, subQ, insideQ, emptyQ, nameQ, srcQ, enumQ, incQ, indQ, codeQ⟩ :=
    satQ.mp ((elem χ closed ρ).mp (sat.mpr ⟨source.omega, source.limit.1, above, hHκ, hHX,
      source.empty, source.name_mem, source.src, source.enumeration.1.1, source.increasing,
      source.indiscernible, source.code⟩))
  have movedCode := Sharp_relative_real_d.image_l W (ZFC.models_zf_l C) i inj full codeQ hwQ srcQ nameQ emptyQ insideQ
    (fun x hx => ordQ.mem (subQ x hx))
  have movedSource := image_smem_l i inj full (ZF.modelsKP W) (ZF.modelsKP (ZFC.models_zf_l C)) srcQ
  obtain ⟨C₀, P, S, T, K, J, A, F, family⟩ :=
    mc_family_exists_l W hwQ (j κ) (j source.c) (j source.X) (j source.B) (j a)
  obtain ⟨Δ, blueprint⟩ := bp_exists_l IQ W (j ω) (j source.c) (j source.X) (j source.B) (j a) (j source.H) J
  have hwM := image_omega_kp_l i inj full W (ZF.modelsKP (ZFC.models_zf_l C)) hwQ
  obtain ⟨_, movedInd⟩ := bp_full_image_l W (ZFC.models_zf_l C) i inj full hwQ hwM srcQ.1
    (fun x hx => (emptyQ x hx).elim) nameQ ordQ subQ insideQ family blueprint indQ enumQ incQ
    (ordQ.transitive (j ω) aboveQ)
  have fixOmega := window.fixed_below ω above
  have zω := source.omega.empty_mem_l (ZFC.models_zf_l C).1 source.empty
  have fixZero := window.fixed_below source.B (source.limit.1.transitive ω above source.B zω)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [value] using movedSource
  · simpa only [value, fixOmega, fixZero, window.fixed_name] using movedInd
  · simpa only [value, fixOmega, fixZero, window.fixed_name, window.fixed_code] using movedCode

end YesMetaZFC.SetTheory.InnerModel
