import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredOrbit
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.DiagonalOrbitBound
import YesMetaZFC.SetTheory.WellFounded.Basic

/-! # 同一正规超幂坍塌的内部临界轨道图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 限制图 `F` 的各边是同一正规对角值。内部序列 `G` 从原临界点出发，
    沿 `F` 递推并在极限序数 `δ` 中严格递增且共尾。 -/
structure SharpMeasuredCriticalGraph_d (ω κ U δ F G : M.Domain)
    (measure : Nm_measure_d κ U) : Prop where
  limit : M.IsLimitOrdinal δ
  restriction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F δ δ
  diagonal : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F ↔
    M.mem x δ ∧ Nu_diagonal_value_d Z measure.ultra x y
  graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω δ
  start : ∀ e, (∀ x, ¬ M.mem x e) → M.PairMember (kp_pair_l (ZF.modelsKP Z)) e κ G
  step : ∀ i j x y, M.SuccessorOf j i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) i x G → M.PairMember (kp_pair_l (ZF.modelsKP Z)) j y G →
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F
  increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G ω
  cofinal : ∀ x, M.mem x δ → ∃ i y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i y G ∧ M.mem x y

private theorem sharp_measured_critical_num_rows_l {ω κ U a δ G : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source) {measure : Nm_measure_d κ U}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω δ)
    (start : ∀ e, (∀ x, ¬ M.mem x e) → M.PairMember (kp_pair_l (ZF.modelsKP Z)) e κ G)
    (step : ∀ i j x y, M.SuccessorOf j i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) i x G → M.PairMember (kp_pair_l (ZF.modelsKP Z)) j y G →
      Nu_diagonal_value_d Z measure.ultra x y) :
    ∀ n i, Num_d n i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) i (window.critical_orbit_l n).val G := by
  intro n
  induction n with
  | zero =>
    intro i ni
    exact start i ni
  | succ n ih =>
    intro j nj
    have jω := num_mem_l Z.1 (k := n + 1) source.omega nj
    obtain ⟨i, ni, next⟩ := nj
    obtain ⟨y, row⟩ := (graph.2.1 j).mp jω
    have fromGraph := step i j (window.critical_orbit_l n).val y next (ih i ni) row
    have fromWindow := window.diagonal (window.critical_orbit_l n).val
    have same := Nu_diagonal_value_d.unique_l fromGraph fromWindow
    have action : (window.critical_orbit_l (n + 1)).val =
        window.image (window.critical_orbit_l n).val :=
      window.action (window.critical_orbit_l n)
    exact Eq.mp (congrArg (fun x : M.Domain => M.PairMember (kp_pair_l (ZF.modelsKP Z)) j x G) (same.trans action.symm)) row

/-- 同一测度的任意实数谓词窗口按标准数码读取同一张图的相应行。 -/
theoremₛ SharpMeasuredCriticalGraph_d.num_row_l {ω κ U a δ F G : M.Domain}
    {measure : Nm_measure_d κ U} (orbit : SharpMeasuredCriticalGraph_d Z ω κ U δ F G measure)
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source)
    {n : Nat} {i : M.Domain} (index : Num_d n i) :
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) i (window.critical_orbit_l n).val G :=
  sharp_measured_critical_num_rows_l Z window (measure := measure) orbit.graph orbit.start
    (fun i j x y next prior row => ((orbit.diagonal x y).mp (orbit.step i j x y next prior row)).2)
    n i index

variable (C : M.Models ZFC)

/-- 取实际临界轨道的最小严格上界，分离原对角的自映射限制，
    并在原模型的 ω 上迭代该限制图。 -/
theoremₛ Sharp_relative_measured_window_m.critical_graph_l {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
    (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source)
    (above : M.mem ω κ) (wf : WellFounded M.mem) :
    ∃ δ F G, SharpMeasuredCriticalGraph_d (ZFC.models_zf_l C) ω κ U δ F G source.measure := by
  let s (n : Nat) := (window.critical_orbit_l n).val
  have next (n : Nat) : s (n + 1) = window.image (s n) :=
    window.action (window.critical_orbit_l n)
  have ord (n : Nat) : M.IsOrdinal (s n) := by
    induction n with
    | zero => exact source.limit.1
    | succ n ih =>
      let ρ : Env M 1 := ⟨fun _ => s n, fun _ => s n⟩
      let φ : Formula 1 1 := KP.ord0_m .newest
      have imageOrd : M.IsOrdinal (window.image (s n)) :=
        (KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l C)) (image_env_l window.image ρ) .newest).mp
          ((window.delta φ (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _) ρ).mp
            ((KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l C)) ρ .newest).mpr ih))
      exact (next n).symm ▸ imageOrd
  have grow {n k : Nat} (before : n < k) : M.mem (s n) (s k) :=
    window.critical_orbit_increasing_l before
  obtain ⟨b, ob, upper⟩ := nu_diagonal_orbit_bound_l C source.measure.ultra source.omega
    above source.measure.complete window.image window.diagonal s ord next
  obtain ⟨δ, ⟨oδ, below⟩, minimal⟩ :=
    SetTheory.WellFounded.min_exists_of_wf_l wf
      (fun d => M.IsOrdinal d ∧ ∀ n, M.mem (s n) d) ⟨b, ob, upper⟩
  have cofinal (x : M.Domain) (xδ : M.mem x δ) : ∃ n, M.mem x (s n) := by
    apply Classical.byContradiction
    intro absent
    have ox := oδ.mem xδ
    refine minimal x ⟨ox, fun n => ?_⟩ xδ
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) (ord n) ox with eq | lt | gt
    · have inc : M.mem (s n) (s (n + 1)) := grow (Nat.lt_succ_self n)
      exact (absent ⟨n + 1, eq ▸ inc⟩).elim
    · exact lt
    · exact (absent ⟨n, gt⟩).elim
  have closed (x : M.Domain) (xδ : M.mem x δ) : M.mem (window.image x) δ := by
    obtain ⟨n, xn⟩ := cofinal x xδ
    have hit := (window.member_image_l x (s n)).mp xn
    exact oδ.transitive (s (n + 1)) (below (n + 1)) (window.image x)
      ((next n).symm ▸ hit)
  obtain ⟨F, restriction, edges⟩ := nu_diagonal_restrict_l C source.measure.ultra source.omega above
    source.measure.complete window.image window.diagonal closed
  have diagonal (x y : M.Domain) : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) x y F ↔
      M.mem x δ ∧ Nu_diagonal_value_d (ZFC.models_zf_l C) source.measure.ultra x y := by
    constructor
    · intro edge
      obtain ⟨inside, eq⟩ := (edges x y).mp edge
      exact ⟨inside, eq.symm ▸ window.diagonal x⟩
    · rintro ⟨inside, cert⟩
      exact (edges x y).mpr ⟨inside, Nu_diagonal_value_d.unique_l cert (window.diagonal x)⟩
  obtain ⟨G, graph, start, step⟩ := ZFC.iterate_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.omega restriction (below 0)
  have rows := sharp_measured_critical_num_rows_l (ZFC.models_zf_l C) window (measure := source.measure) graph start
    (fun i j x y next prior row => ((diagonal x y).mp (step i j x y next prior row)).2)
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l C)) source.omega).mp (wf.apply ω)
  have limit : M.IsLimitOrdinal δ := by
    refine ⟨oδ, ⟨κ, below 0⟩, fun x xδ => ?_⟩
    obtain ⟨n, xn⟩ := cofinal x xδ
    exact ⟨s n, below n, xn⟩
  refine ⟨δ, F, G, limit, restriction, diagonal, graph, start, step, ?_, ?_⟩
  · refine ⟨⟨⟨source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C)), graph.1, graph.2.1⟩,
        fun _ _ _ row => oδ.mem (graph.output_mem_of_pairMember row)⟩, ?_⟩
    intro i iω j jω ij x y xi yj
    obtain ⟨n, ni⟩ := standard i iω
    obtain ⟨k, kj⟩ := standard j jω
    have xEq : x = s n := graph.1.2 i x (s n) xi (rows n i ni)
    have yEq : y = s k := graph.1.2 j y (s k) yj (rows k j kj)
    rw [xEq, yEq]
    exact grow ((num_lt_iff_l (ZF.modelsKP (ZFC.models_zf_l C)) ni kj).mp ij)
  · intro x xδ
    obtain ⟨n, xn⟩ := cofinal x xδ
    obtain ⟨i, ni⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l C)) n
    exact ⟨i, s n, rows n i ni, xn⟩

end YesMetaZFC.SetTheory.InnerModel
