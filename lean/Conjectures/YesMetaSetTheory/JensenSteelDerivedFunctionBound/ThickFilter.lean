import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickClubIntersection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.DependentChoice

/-! # 短强厚集交与厚集滤子

Jensen–Steel 4.16 的集合及完备性部分。allowed 是栈高度上通过 4.15(b)
的序数集合。对短族的厚集先在背景 ZFC 模型中收集强厚见证，再取见证
的 τ-闭无界交。滤子和索引为模型中的实际集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Js_tau_club_d / js_tau_club_m[𝒞] (δ τ C) in M using I :=
  ⟪C ⊆ δ ∧ Oc_unbounded_d(δ, C) ∧ ∀ η ∈ δ,
    Formula.satisfies_isCofinality_iff(τ, η) → Oc_acc_d(C, η) → η ∈ C⟫

set_predicate Js_strong_thick_d / js_strong_thick_m[𝒞] (δ τ allowed C) in M using I :=
  ⟪Js_tau_club_d(δ, τ, C) ∧ C ⊆ allowed⟫

set_predicate Js_thick_d / js_thick_m[𝒞] (X δ τ allowed A) in M using I :=
  ⟪A ⊆ X ∧ ∃ C, Js_strong_thick_d(δ, τ, allowed, C) ∧ C ⊆ A⟫

/-- 非空短族的精确交仍强厚。高度的背景共尾度条件在整族中固定。 -/
theoremₛ js_strong_thick_intersection_l (Z : M.Models ZF) {ω δ κ τ length family G allowed}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κ δ) (regular : M.IsRegularCardinal I τ)
    (ωsmall : M.mem ω κ) (τsmall : M.mem τ κ) (small : M.mem length κ)
    (fn : Fn0_d length family G) (nonempty : ∃ i, M.mem i length)
    (rows : ∀ i C, Rd_entry_d i C G → Js_strong_thick_d I δ τ allowed C) :
    ∃ T, Js_strong_thick_d I δ τ allowed T ∧
      ∀ η, M.mem η T ↔ M.mem η δ ∧ ∀ i C, Rd_entry_d i C G → M.mem η C := by
  obtain ⟨T, spec, unbounded, closed⟩ := tau_closed_family_intersection_l I Z hω hcf
    ωsmall small τsmall regular fn
    (fun i C edge => ⟨(rows i C edge).1.1, (rows i C edge).1.2.1⟩)
    (fun i C edge => (rows i C edge).1.2.2)
  obtain ⟨i, hi⟩ := nonempty
  obtain ⟨C, _, edge⟩ := fn.2.1 i hi
  exact ⟨T, ⟨⟨fun η hη => ((spec η).mp hη).1, unbounded, closed⟩,
    fun η hη => (rows i C edge).2 η (((spec η).mp hη).2 i C edge)⟩, spec⟩

private set_predicate Js_thick_witness_d / js_thick_witness_m[𝒞] (δ τ allowed H i C) in M using I
    satisfies js_thick_witness_sat_l :=
  ⟪Js_strong_thick_d(δ, τ, allowed, C) ∧ ∃ A, rd_entry0_sat_l(i, A, H) ∧ C ⊆ A⟫

section Complete

variable (choice : M.Models ZFC)

/-- 从实际短族中统一选取强厚证据，构造厚集滤子的实际精确交。 -/
private theoremₛ js_thick_filter_complete_l {ω δ κ τ Ω X allowed U}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X)
    (spec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) X δ τ allowed A)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) X δ τ allowed X) :
    Ed_complete_d Ω X U := by
  have ZFmodel : M.Models ZF := (ZFC.models_zf_l choice)
  intro length small H fn
  obtainₛ A, intersection := ⟪x ∈ X |
    ∀ i ∈ length, ∀ B ∈ U, rd_entry0_sat_l(i, B, H) → x ∈ B⟫
  refine ⟨A, (spec A).mpr ⟨fun x hx => ((intersection x).mp hx).1, ?_⟩, intersection⟩
  by_cases nonempty : ∃ i, M.mem i length
  · obtainₛ P, hp := ⟪𝒫(δ)⟫
    let ρ : Env M 4 :=
      ((((⟨Fin.elim0, fun _ => δ⟩ : Env M 0).push δ).push τ).push allowed).push H
    let φ : BinarySchema 4 := {
      code := closedₛ js_thick_witness_m kpair_convention_l (.bound 5) (.bound 4)
        (.bound 3) (.bound 2) (.bound 1) .newest
    }
    have read i C : φ.denote ρ i C ↔ Js_thick_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) δ τ allowed H i C := by
      simp only [schema_read, φ, js_thick_witness_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) choice.1,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
        Term.eval_bound_five_push]
      rfl
    obtain ⟨G, gf, witness⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) choice φ ρ (X := length) (Y := P)
      (fun i hi => by
        obtain ⟨B, hBU, edge⟩ := fn.2.1 i hi
        obtain ⟨_, C, strong, sub⟩ := (spec B).mp hBU
        exact ⟨C, (hp C).mpr strong.1.1, (read i C).mpr ⟨strong, B, edge, sub⟩⟩)
    have g := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l choice)) gf
    have rows i C (edge : Rd_entry_d i C G) := (read i C).mp (witness i C edge)
    obtain ⟨T, strong, hT⟩ := js_strong_thick_intersection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) (ZFC.models_zf_l choice) hω hcf regular
      (Ωκ ω ωΩ) (Ωκ τ τΩ) (Ωκ length small) g nonempty
      (fun i C edge => (rows i C edge).1)
    refine ⟨T, strong, fun x hx => (intersection x).mpr ⟨δX x (((hT x).mp hx).1), ?_⟩⟩
    intro i hi B hBU edge
    obtain ⟨C, _, iC⟩ := g.2.1 i hi
    obtain ⟨_, B', iB', sub⟩ := rows i C iC
    have equal := fn.2.2 i hi B' (fn.bound_l iB').2 B hBU iB' edge
    exact equal ▸ sub x (((hT x).mp hx).2 i C iC)
  · obtain ⟨_, T, strong, sub⟩ := top
    exact ⟨T, strong, fun x hx => (intersection x).mpr
      ⟨sub x hx, fun i hi => (nonempty ⟨i, hi⟩).elim⟩⟩

/-- 厚集是栈载体上的实际 Ω-完备真滤子。假设栈自身为厚集。 -/
theoremₛ js_thick_filter_exists_l {ω δ κ τ Ω X allowed}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) X δ τ allowed X) :
    ∃ U, (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) X δ τ allowed A) ∧
      FilterZF.IsFilter_d (ℳ := M) X U ∧ FilterZF.Proper_d (ℳ := M) U ∧
      Ed_complete_d Ω X U := by
  have ZFmodel : M.Models ZF := (ZFC.models_zf_l choice)
  obtainₛ U, hU := ⟪A ∈ 𝒫(X) | Js_thick_d(X, δ, τ, allowed, A)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice)))
  have spec A : M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) X δ τ allowed A := by
    change M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice))) X δ τ allowed A
    exact (hU A).trans ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have complete := js_thick_filter_complete_l choice hω hcf regular ωΩ τΩ Ωκ δX spec top
  refine ⟨U, spec, ⟨fun A hA => ((spec A).mp hA).1, (spec X).mpr top, ?_, ?_⟩, ?_, complete⟩
  · intro A B hA ab bx
    obtain ⟨_, C, strong, ca⟩ := (spec A).mp hA
    exact (spec B).mpr ⟨bx, C, strong, fun x hx => ab x (ca x hx)⟩
  · intro A B hA hB
    obtain ⟨zero, empty, zω⟩ := hω.1.1
    obtain ⟨one, succ, oω⟩ := hω.1.2 zero zω
    have different : one ≠ zero := fun eq => empty zero (eq ▸ succ.predecessor_mem)
    obtainₛ F, ff, edge := ⟪i ∈ ω ↦ Y ∈ U |
      (i = zero ∧ Y = A) ∨ (i ≠ zero ∧ Y = B)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l choice)))
    case total =>
      intro i _
      by_cases eq : i = zero
      · exact ⟨A, Or.inl ⟨eq, rfl⟩⟩
      · exact ⟨B, Or.inr ⟨eq, rfl⟩⟩
    case unique =>
      intro i _ Y V hy hv
      rcases hy with ⟨iz, rfl⟩ | ⟨inz, rfl⟩
      · exact hv.elim (fun h => h.2.symm) (fun h => (h.1 iz).elim)
      · exact hv.elim (fun h => (inz h.1).elim) (fun h => h.2.symm)
    case bound =>
      intro i Y _ hy
      exact hy.elim (fun h => h.2.symm ▸ hA) (fun h => h.2.symm ▸ hB)
    obtain ⟨T, ht, hT⟩ := complete ω ωΩ F (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l choice)) ff)
    have zeroA := (edge zero A).mpr ⟨zω, Or.inl ⟨rfl, rfl⟩⟩
    have oneB := (edge one B).mpr ⟨oω, Or.inr ⟨different, rfl⟩⟩
    exact ⟨T, ht, fun x hx => ((hT x).mp hx).2 zero zω A hA zeroA,
      fun x hx => ((hT x).mp hx).2 one oω B hB oneB⟩
  · intro A hA
    obtain ⟨_, C, strong, ca⟩ := (spec A).mp hA
    obtain ⟨_, seq⟩ := hcf.hasCofinalSequence
    obtain ⟨β, hβ⟩ := seq.isLimitOrdinal.2.1
    obtain ⟨x, hx, _⟩ := strong.1.2.1 β hβ
    exact ⟨x, ca x hx⟩

end Complete

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
