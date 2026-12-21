import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.CoordinateGraphs
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullSeedEvaluation
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailHistory

/-! # Devlin §4.2 的内部坐标枚举与不可分辨集 -/

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal

universe u

variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) in
/-- 从尾集历史图的一行读出对应原壳中的最小坐标。 -/
set_predicate Sharp_history_coordinate_d / sharp_history_coordinate_m (ω c C b γ F i y) in M using J :=
  ⟪∃ U, Formula.satisfies_orderedPairMem_iff(i,U,F) ∧ Sharp_hull_coordinate_d(ω,c,C,b,γ,U,y)⟫

variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 用同一个实际尾集历史构造严格递增的坐标图和它的不可分辨值域。
    背景分离与替代使用内部公式码以及每个原壳中的最小序数。 -/
theoremₛ sharp_tail_history_coordinates_l (ZC : M.Models ZFC)
    {ω κ θ U F c R B u₀ : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (wκ : M.mem ω κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (γ : (rt_model_l C hn).Domain) (critical : M.IsOrdinal γ.val)
    (e : (rt_model_l C hn).Domain → (rt_model_l C hn).Domain) (elem : Pe_d e)
    (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : (rt_model_l C hn).Domain, M.mem x.val γ.val → e x = x)
    (fixedBase : ∀ x : (rt_model_l C hn).Domain, M.mem x.val U → e x = x)
    (base : ∀ x, M.mem x U → M.mem x κ ∧
      M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ U F)
    (large : ∀ i V, Rd_entry_d i V F →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ V)
    (param : M.MemberSubset B γ.val) (default : M.mem u₀ γ.val) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ b E H, M.mem b C ∧ (∀ t, ¬ M.mem t b) ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      (∀ i y, Rd_entry_d i y E ↔
        M.mem i θ ∧ Sharp_history_coordinate_d I ω c C b γ.val F i y) ∧
      (∀ E', M.IsSetRelation I E' →
        (∀ i y, Rd_entry_d i y E' ↔
          M.mem i θ ∧ Sharp_history_coordinate_d I ω c C b γ.val F i y) → E' = E) ∧
      (∀ x, M.mem x H ↔ ∃ i, Rd_entry_d i x E) ∧
      (∀ x, M.mem x H → M.mem x κ ∧ M.mem γ.val x) ∧
      Mc_shift_d I ω c C B u₀ H ∧ Mc_indiscernible_d I ω c C B u₀ H := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let N := rt_model_l C hn
  let Stage := {i : M.Domain // M.mem i θ}
  let earlier (i j : Stage) := M.mem i.val j.val
  have rows (i : Stage) : ∃ V, Rd_entry_d i.val V F :=
    (history.sequence.2.2 i.val).mp i.property
  obtain_dep ⟨V, readV⟩ := Classical.axiomOfChoice rows
  have root (i : Stage) : M.MemberSubset (V i) U :=
    fun x hx => ((history.read i.val (V i) (readV i) x).mp hx).1
  have tails (i : Stage) : M.MemberSubset (V i) C := by
    intro x hx
    obtain ⟨bound, cardinal⟩ := base x (root i x hx)
    exact (height x cardinal.1).mpr bound
  have nested {i j : Stage} (ij : earlier i j) :=
    history.density_l ij (readV i) (readV j)
  have d : SharpDevlinTails_d ZC hn earlier κ ω γ e V :=
    ⟨hw, card, wκ, layer, height, critical, elem, moved, fixedLower,
      fun i x hx => fixedBase x (root i x.val hx),
      fun i j ij => (nested ij).1, fun i => large i.val (V i) (readV i),
      fun i j ij x hx => ⟨(base x (root j x hx)).2, (nested ij).2 x hx⟩,
      fun a _ i => sharp_ordinal_hull_exists_l Z hw standard card.1 layer a (tails i)⟩
  have compare (i j : Stage) : i = j ∨ earlier i j ∨ earlier j i := by
    rcases history.sequence.1.compare_eq_l Z.1 i.property j.property with eq | ij | ji
    · exact Or.inl (Subtype.ext eq)
    · exact Or.inr (Or.inl ij)
    · exact Or.inr (Or.inr ji)
  obtain_dep ⟨s, ordinal, order, shells, shifts⟩ :=
    d.coordinate_shifts_with_shells_l ZC compare standard model param default
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  have inhabited : ∃ x, M.mem x C := hn.elim fun x => ⟨x.val, x.property⟩
  obtain_dep ⟨b, bC, minimal⟩ := KP.mem_minimal_exists_d k inhabited
  let bottom : N.Domain := ⟨b, bC⟩
  have empty (t : M.Domain) : ¬ M.mem t b := fun ht => minimal t (tr b bC t ht) ht
  have row (i : Stage) : Sharp_history_coordinate_d I ω c C b γ.val F i.val (s i).val := by
    obtain_dep ⟨X, shell, inShell, least⟩ := shells i
    exact ⟨V i, readV i, shell.coordinate_l Z hw standard model tr bottom empty
      (s i) (ordinal i).1 (ordinal i).2 inShell least⟩
  have unique {i x y : M.Domain}
      (first : Sharp_history_coordinate_d I ω c C b γ.val F i x)
      (second : Sharp_history_coordinate_d I ω c C b γ.val F i y) : x = y := by
    obtain ⟨U₁, iU₁, h₁⟩ := first
    obtain ⟨U₂, iU₂, h₂⟩ := second
    have same := history.sequence.2.1.2 i U₁ U₂ iU₁ iU₂
    subst U₂
    exact Sharp_hull_coordinate_d.unique_l Z h₁ h₂
  let crit := γ.val
  obtainₛ H, range, E, graph, spec := ⟪i ∈ θ ↦ y | Sharp_history_coordinate_d(ω,c,C,b,crit,F,i,y)⟫ using I
  case total =>
    intro i hi
    exact ⟨(s ⟨i, hi⟩).val, row ⟨i, hi⟩⟩
  have readAt {i y : M.Domain} (hi : M.mem i θ) (iy : Rd_entry_d i y E) :
      (s ⟨i, hi⟩).val = y :=
    unique (row ⟨i, hi⟩) ((spec i y).mp iy).2
  have increasing : M.IsIncreasingOrdinalSequence I E θ := by
    refine ⟨⟨⟨history.sequence.1, graph.1, graph.2.1⟩, ?_⟩, ?_⟩
    · intro i hi y iy
      exact (readAt hi iy) ▸ (ordinal ⟨i, hi⟩).1
    · intro i hi j hj ij x y ix jy
      exact (readAt hi ix) ▸ (readAt hj jy) ▸ order ⟨i, hi⟩ ⟨j, hj⟩ ij
  have rangeGraph x : M.mem x H ↔ ∃ i, Rd_entry_d i x E :=
    (range x).trans ⟨fun ⟨i, h⟩ => ⟨i, (spec i x).mpr h⟩,
      fun ⟨i, h⟩ => ⟨i, (spec i x).mp h⟩⟩
  have onto x (hx : M.mem x H) : ∃ i, M.mem i θ ∧ Rd_entry_d i x E := by
    obtain ⟨i, ix⟩ := (rangeGraph x).mp hx
    exact ⟨i, graph.input_mem_of_pairMember ix, ix⟩
  have bij : M.IsSetBijectionFromTo I E θ H := by
    refine ⟨⟨graph, ?_⟩, onto⟩
    intro i j x ix jx
    have hi := graph.input_mem_of_pairMember ix
    have hj := graph.input_mem_of_pairMember jx
    rcases history.sequence.1.compare_eq_l Z.1 hi hj with eq | ij | ji
    · exact eq
    · exact (KP.mem_irrefl_d k x (increasing.2 i hi j hj ij x x ix jx)).elim
    · exact (KP.mem_irrefl_d k x (increasing.2 j hj i hi ji x x jx ix)).elim
  have readRange x : M.mem x H ↔ ∃ i : Stage, (s i).val = x := by
    constructor
    · intro hx
      obtain ⟨i, hi, ix⟩ := onto x hx
      exact ⟨⟨i, hi⟩, readAt hi ix⟩
    · rintro ⟨i, rfl⟩
      exact (rangeGraph _).mpr ⟨i.val, (spec _ _).mpr ⟨i.property, row i⟩⟩
  have bounds x (hx : M.mem x H) : M.mem x κ ∧ M.mem γ.val x := by
    obtain ⟨i, rfl⟩ := (readRange x).mp hx
    exact ⟨(height _ (ordinal i).1).mp (s i).property, (ordinal i).2⟩
  have canonical E' (relation : M.IsSetRelation I E')
      (other : ∀ i y, Rd_entry_d i y E' ↔
        M.mem i θ ∧ Sharp_history_coordinate_d I ω c C b γ.val F i y) : E' = E :=
    Structure.IsSetRelation.eq_of_pairMember_iff Z.1 relation graph.1.1
      (fun i y => (other i y).trans (spec i y).symm)
  exact ⟨b, E, H, bC, empty, bij, increasing, spec, canonical, rangeGraph, bounds, shifts H readRange⟩

end YesMetaZFC.SetTheory.InnerModel
