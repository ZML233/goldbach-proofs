import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickCofinalityTrace
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickLimitBasis

/-! # 从栈内共尾度和临界点集合得到厚集滤子

对栈高度中的极限点，将共尾度公式相对化到实际传递载体。分离出栈内
共尾度避开给定临界点集的点。若背景禁止共尾度 τ 的临界点，那么所有
背景共尾度为 τ 的点都在该集合内，并见证整个栈为厚集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}
variable {X : M.Domain} (hx : M.TransitiveSet X)
  (nx : Nonempty {x // M.mem x X})
  (pair : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)

/-- 分离出栈内极限共尾度避开临界点集合的序数。 -/
theoremₛ js_stack_allowed_limits_exists_l (Z : M.Models ZF) {δ critical : M.Domain}
    (inside : M.MemberSubset δ X) :
    ∃ A, ∀ η, M.mem η A ↔ ∃ hη : M.mem η δ, ∃ μ : ((rt_model_l X nx)).Domain,
      ((rt_model_l X nx)).IsCofinality (rt_pair_l hx nx Z.1 pair) μ ⟨η, inside η hη⟩ ∧
        ¬ M.mem μ.val critical := by
  let J := rt_pair_l hx nx Z.1 pair
  let ψ : Formula 1 2 := Formula.isCofinality kpair_convention_l (.bound 1) .newest
  have ψclosed : ψ.FreeClosed := by
    dsimp [ψ]
    apply Formula.isCofinality_freeClosed <;> rfl
  let terms : Fin 2 → Term 4 := Fin.cases (.bound 1) (fun _ => .newest)
  let code : Formula 1 3 :=
    Formula.existsMem (.bound 2) (.conj (.neg (.mem .newest (.bound 2)))
      (lr_rel_m ψ (.bound 3) terms))
  have closed : code.FreeClosed :=
    ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩,
      lr_rel_closed_l ψ ψclosed (.bound 3) terms rfl (Fin.cases rfl (fun _ => rfl))⟩⟩
  let φ : UnarySchema 2 := { code := closedₛ[closed] code }
  let ρ : Env M 2 := ((⟨Fin.elim0, fun _ => X⟩ : Env M 0).push X).push critical
  have read η (hη : M.mem η δ) : φ.denote ρ η ↔
      ∃ μ : ((rt_model_l X nx)).Domain, ((rt_model_l X nx)).IsCofinality J μ ⟨η, inside η hη⟩ ∧ ¬ M.mem μ.val critical := by
    have cfr (μ : ((rt_model_l X nx)).Domain) :
        Formula.satisfies ((ρ.push η).push μ.val) (lr_rel_m ψ (.bound 3) terms) ↔
          ((rt_model_l X nx)).IsCofinality J μ ⟨η, inside η hη⟩ := by
      let σ : Env ((rt_model_l X nx)) 2 := ⟨Fin.cases ⟨η, inside η hη⟩ (fun _ => μ), fun _ => μ⟩
      exact (sc_relative_sat_l hx nx ψ ψclosed σ ((ρ.push η).push μ.val) (.bound 3)
        terms rfl (Fin.cases rfl (fun _ => rfl))).trans
          (Formula.satisfies_isCofinality_iff J (rt_model_ext_l Z.1 hx nx) σ (.bound 1) .newest)
    simp only [schema_read, φ, code, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    change (∃ μ, M.mem μ X ∧ ¬ M.mem μ critical ∧
      Formula.satisfies ((ρ.push η).push μ) (lr_rel_m ψ (.bound 3) terms)) ↔ _
    exact ⟨fun ⟨μ, hμ, avoids, rel⟩ => ⟨⟨μ, hμ⟩, (cfr ⟨μ, hμ⟩).mp rel, avoids⟩,
      fun ⟨μ, rel, avoids⟩ => ⟨μ.val, μ.property, avoids, (cfr μ).mpr rel⟩⟩
  obtain ⟨A, spec⟩ := ZF.separation_exists_d Z φ ρ δ
  exact ⟨A, fun η => (spec η).trans
    ⟨fun ⟨hη, h⟩ => ⟨hη, (read η hη).mp h⟩,
      fun ⟨hη, h⟩ => ⟨hη, (read η hη).mpr h⟩⟩⟩

section Filter

variable (C : M.Models ZFC)

/-- 从栈高的共尾度下界、实际共尾度见证和背景禁用条件得到厚集滤子。 -/
theoremₛ js_thick_filter_of_forbidden_criticals_l {ω Ω δ κ τ critical : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (inside : M.MemberSubset δ X)
    (forbidden : ∀ μ, M.mem μ critical → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ μ)
    (relativeExists : ∀ η (hη : M.mem η δ), M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ η →
      ∃ μ : ((rt_model_l X nx)).Domain, ((rt_model_l X nx)).IsCofinality (rt_pair_l hx nx C.1 pair) μ ⟨η, inside η hη⟩) :
    ∃ A F, (∀ η, M.mem η A ↔ ∃ hη : M.mem η δ, ∃ μ : ((rt_model_l X nx)).Domain,
      ((rt_model_l X nx)).IsCofinality (rt_pair_l hx nx C.1 pair) μ ⟨η, inside η hη⟩ ∧ ¬ M.mem μ.val critical) ∧
      (∀ B, M.mem B F ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X δ τ A B) ∧
      (∀ B, M.mem B F ↔ M.MemberSubset B X ∧
        ∃ Q, Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ τ Q ∧ M.MemberSubset Q B) ∧
      FilterZF.IsFilter_d (ℳ := M) X F ∧ FilterZF.Proper_d (ℳ := M) F ∧ Ed_complete_d Ω X F := by
  obtain ⟨A, allowed⟩ := js_stack_allowed_limits_exists_l hx nx pair (ZFC.models_zf_l C) (critical := critical) inside
  obtain ⟨f, cofinal⟩ := hcf.hasCofinalSequence
  have club := oc_self_club_l cofinal.isLimitOrdinal
  obtain ⟨T, trace, unbounded, closed, avoids⟩ :=
    tau_trace_avoids_stack_criticals_l (ZFC.models_zf_l C) hx nx pair hcf regular (Ωκ τ τΩ) club
      inside (fun μ => M.mem μ critical) forbidden relativeExists
  have subset : M.MemberSubset T δ := fun η hη => ((trace η).mp hη).1
  have onTrace η (hη : M.mem η T) : M.mem η A := by
    obtain ⟨_, μ, rel, avoid⟩ := avoids η hη
    exact (allowed η).mpr ⟨subset η hη, μ, rel, avoid⟩
  have top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X δ τ A X :=
    ⟨fun _ hx => hx, T, ⟨⟨subset, unbounded, closed⟩, onTrace⟩,
      fun η hη => inside η (subset η hη)⟩
  obtain ⟨F, spec, filter, proper, complete⟩ :=
    js_thick_filter_exists_l C hω hcf regular ωΩ τΩ Ωκ inside top
  refine ⟨A, F, allowed, spec, ?_, filter, proper, complete⟩
  have agree η (ηδ : M.mem η δ) (ηcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ η) :
      M.mem η A ↔ M.mem η δ :=
    ⟨fun _ => ηδ, fun _ => onTrace η ((trace η).mpr ⟨ηδ, ηcf⟩)⟩
  intro B
  refine (spec B).trans ((js_thick_same_tau_trace_l (ZFC.models_zf_l C) hω hcf regular
    (Ωκ ω ωΩ) (Ωκ τ τΩ) agree B).trans ?_)
  exact ⟨fun ⟨sub, Q, strong, QB⟩ => ⟨sub, Q, strong.1, QB⟩,
    fun ⟨sub, Q, hQ, QB⟩ => ⟨sub, Q, ⟨hQ, hQ.1⟩, QB⟩⟩

end Filter

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
