import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # 栈高度上的共同聚点

Jensen–Steel 4.16(a) 的共尾度步骤。对少于栈高度之共尾度的无界集族，构造一个
共同聚点 club。高度本身可以是奇异序数。若各集合在共尾度为 τ 的聚点闭合，则
club 中共尾度为 τ 的点都在交集中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate js_next_member_d / js_next_member_m (H γ i η) in M
    satisfies js_next_member_sat_l :=
  ⟪γ ∈ η ∧ ∃ A, rd_entry0_sat_l(i, A, H) ∧ η ∈ A⟫

private set_predicate js_common_bound_d / js_common_bound_m (H γ b) in M
    satisfies js_common_bound_sat_l :=
  ⟪γ ∈ b ∧ ∀ i A, rd_entry0_sat_l(i, A, H) →
    ∃ η ∈ b, γ ∈ η ∧ η ∈ A⟫

/-- 给定下界，先取各集在下界之上的最小点，再用栈高度的共尾度控制这些点。 -/
private theoremₛ exists_common_bound_l (Z : M.Models ZF) {δ κ length family H}
    (lim : M.IsLimitOrdinal δ) (cf : M.IsCofinality I κ δ) (small : M.mem length κ)
    (fn : Fn0_d length family H)
    (row : ∀ i A, Rd_entry_d i A H → M.MemberSubset A δ ∧ Oc_unbounded_d δ A)
    {γ : M.Domain} (hγ : M.mem γ δ) :
    ∃ b, M.mem b δ ∧ M.mem γ b ∧
      ∀ i A, Rd_entry_d i A H → ∃ η, M.mem η b ∧ M.mem γ η ∧ M.mem η A := by
  let ρ : Env M 2 := ((⟨Fin.elim0, fun _ => H⟩ : Env M 0).push H).push γ
  let φ : BinarySchema 2 := {
    code := closedₛ js_next_member_m (.bound 3) (.bound 2) (.bound 1) .newest
  }
  have read i η : φ.denote ρ i η ↔
      M.mem γ η ∧ ∃ A, Rd_entry_d i A H ∧ M.mem η A := by
    simp only [schema_eval, φ, js_next_member_m, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_exists_iff, rd_entry0_sat_l Z.1,
      Definitional.Term.eval_weaken, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
  obtain_dep ⟨F₀, fn₀, values⟩ := zf_least_in_ordinal_l Z φ ρ lim.1 (X := length)
    (fun i hi => by
      obtain ⟨A, _, iA⟩ := fn.2.1 i hi
      obtain ⟨η, ηA, γη⟩ := (row i A iA).2 γ hγ
      exact ⟨η, (row i A iA).1 η ηA, (read i η).mpr ⟨γη, A, iA, ηA⟩⟩)
  obtain_dep ⟨F, hF, edge⟩ := fn0_to_interp_l I Z fn₀
  obtainₛ R, range := ⟪ranₛ(F)⟫
  obtain_dep ⟨a, ha, bounds⟩ :=
    (cf.range_bounded_of_domain_mem Z I small hF range).exists_bound
  have aboveBoth : ∃ b, M.mem b δ ∧ M.mem γ b ∧ M.mem a b := by
    rcases lim.1.compare_eq_l Z.1 hγ ha with eq | γa | aγ
    · subst a
      obtain ⟨b, hb, γb⟩ := lim.2.2 γ hγ
      exact ⟨b, hb, γb, γb⟩
    · obtain ⟨b, hb, ab⟩ := lim.2.2 a ha
      exact ⟨b, hb, (lim.1.mem hb).transitive a ab γ γa, ab⟩
    · obtain ⟨b, hb, γb⟩ := lim.2.2 γ hγ
      exact ⟨b, hb, γb, (lim.1.mem hb).transitive γ γb a aγ⟩
  obtain ⟨b, hb, γb, ab⟩ := aboveBoth
  refine ⟨b, hb, γb, fun i A iA => ?_⟩
  have hi := (fn.bound_l iA).1
  obtain ⟨η, _, iη⟩ := hF.2.2 i hi
  have ηb : M.mem η b := by
    rcases bounds η ((range η).mpr ⟨i, iη⟩) with rfl | ηa
    · exact ab
    · exact (lim.1.mem hb).transitive a ab η ηa
  obtain ⟨γη, B, iB, ηB⟩ := (read i η).mp (values i η ((edge i η).mp iη)).2.2
  have eq := fn.2.2 i hi B (fn.bound_l iB).2 A (fn.bound_l iA).2 iB iA
  exact ⟨η, ηb, γη, eq ▸ ηB⟩

/-- 少于高度共尾度的无界集族具有一个共同聚点闭无界集。 -/
theoremₛ common_accumulation_club_l (Z : M.Models ZF) {ω δ κ length family H}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κ δ)
    (ωsmall : M.mem ω κ) (small : M.mem length κ)
    (fn : Fn0_d length family H)
    (row : ∀ i A, Rd_entry_d i A H → M.MemberSubset A δ ∧ Oc_unbounded_d δ A) :
    ∃ D, Oc_club_d δ D ∧ ∀ α, M.mem α D →
      ∀ i A, Rd_entry_d i A H → Oc_acc_d A α := by
  obtain ⟨_, cofinal⟩ := hcf.hasCofinalSequence
  have lim := cofinal.isLimitOrdinal
  obtainₛ D, spec := ⟪α ∈ δ |
    Formula.satisfies_isLimitOrdinal_iff(α) ∧
    ∀ i A, rd_entry0_sat_l(i, A, H) → ∀ x ∈ α, ∃ η ∈ α, x ∈ η ∧ η ∈ A⟫
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => H⟩ : Env M 0).push H
  let φ : BinarySchema 1 := {
    code := closedₛ js_common_bound_m (.bound 2) (.bound 1) .newest
  }
  have read γ b : φ.denote ρ γ b ↔
      M.mem γ b ∧ ∀ i A, Rd_entry_d i A H → ∃ η, M.mem η b ∧ M.mem γ η ∧ M.mem η A := by
    simp only [schema_eval, φ, js_common_bound_m, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1, Definitional.Term.eval_weaken,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  obtain_dep ⟨G₀, fn₀, values⟩ := zf_least_in_ordinal_l Z φ ρ lim.1 (X := δ)
    (fun γ hγ => (exists_common_bound_l I Z lim hcf small fn row hγ).imp
      fun b hb => ⟨hb.1, (read γ b).mpr hb.2⟩)
  obtain_dep ⟨G, hG, edge⟩ := fn0_to_interp_l I Z fn₀
  refine ⟨D, ⟨⟨fun α hα => ((spec α).mp hα).1, ?_⟩, ?_⟩, ?_⟩
  · intro α hα acc
    refine (spec α).mpr ⟨hα, acc.limit_l (lim.1.mem hα), fun i A iA x hx => ?_⟩
    obtain ⟨ζ, ζα, xζ, ζD⟩ := acc.2 x hx
    obtain ⟨η, ηζ, xη, ηA⟩ := ((spec ζ).mp ζD).2.2 i A iA x xζ
    exact ⟨η, (lim.1.mem hα).transitive ζ ζα η ηζ, xη, ηA⟩
  · intro β hβ
    obtain ⟨β₀, hβ₀, ββ₀⟩ := lim.2.2 β hβ
    obtain_dep ⟨g, hg, startEdge, successorEdge⟩ := ZFC.iterate_l I Z hω hG hβ₀
    obtainₛ R, range := ⟪ranₛ(g)⟫
    obtainₛ α, union := ⟪⋃R⟫
    obtain_dep ⟨b, hb, rb⟩ := (hcf.range_bounded_of_domain_mem Z I ωsmall hg range).exists_bound
    have rδ {γ} (rγ : M.mem γ R) : M.mem γ δ := by
      obtain ⟨n, e⟩ := (range γ).mp rγ
      exact hg.output_mem_of_pairMember e
    have αb : M.MemberSubset α b := by
      intro x hx
      obtain ⟨γ, rγ, xγ⟩ := (union x).mp hx
      rcases rb γ rγ with rfl | γb
      · exact xγ
      · exact (lim.1.mem hb).transitive γ γb x xγ
    have αtrans : M.TransitiveSet α := by
      intro x hx y yx
      obtain ⟨γ, rγ, xγ⟩ := (union x).mp hx
      exact (union y).mpr ⟨γ, rγ, (lim.1.mem (rδ rγ)).transitive x xγ y yx⟩
    have αord : M.IsOrdinal α :=
      Structure.IsOrdinal.of_transitive_subset (lim.1.mem hb) αb αtrans
    have hα : M.mem α δ := ordinal_down_l (ZF.modelsKP Z) αord lim.1 αb hb
    obtain ⟨zero, hz, _⟩ := hω.1.1
    have β₀R : M.mem β₀ R := (range β₀).mpr ⟨zero, startEdge zero hz⟩
    have βα : M.mem β α := (union β).mpr ⟨β₀, β₀R, ββ₀⟩
    have advance {γ} (rγ : M.mem γ R) :
        ∃ v, M.mem v R ∧ M.mem γ v ∧
          ∀ i A, Rd_entry_d i A H → ∃ η, M.mem η v ∧ M.mem γ η ∧ M.mem η A := by
      obtain ⟨n, nγ⟩ := (range γ).mp rγ
      obtain ⟨m, mn, hmw⟩ := hω.1.2 n (hg.input_mem_of_pairMember nγ)
      obtain ⟨v, _, mv⟩ := hg.2.2 m hmw
      have e := (edge γ v).mp (successorEdge n m γ v mn nγ mv)
      exact ⟨v, (range v).mpr ⟨m, mv⟩, (read γ v).mp (values γ v e).2.2⟩
    have αlim : M.IsLimitOrdinal α := by
      refine ⟨αord, ⟨β, βα⟩, fun x hx => ?_⟩
      obtain ⟨γ, rγ, xγ⟩ := (union x).mp hx
      obtain ⟨v, rv, γv, _⟩ := advance rγ
      exact ⟨γ, (union γ).mpr ⟨v, rv, γv⟩, xγ⟩
    refine ⟨α, (spec α).mpr ⟨hα, αlim, fun i A iA x hx => ?_⟩, βα⟩
    obtain ⟨γ, rγ, xγ⟩ := (union x).mp hx
    obtain ⟨v, rv, _, hstep⟩ := advance rγ
    obtain ⟨η, ηv, γη, ηA⟩ := hstep i A iA
    have ηα := (union η).mpr ⟨v, rv, ηv⟩
    exact ⟨η, ηα, (αord.mem ηα).transitive γ γη x xγ, ηA⟩
  · intro α hα i A iA
    obtain ⟨_, limα, acc⟩ := (spec α).mp hα
    have points := acc i A iA
    obtain ⟨x, hx⟩ := limα.2.1
    obtain ⟨η, ηα, _, ηA⟩ := points x hx
    exact ⟨⟨η, ηα, ηA⟩, points⟩

/-- 对 τ-闭集族，共同 club 的共尾度 τ 切片完全落在交集中。 -/
theoremₛ tau_closed_family_contains_club_trace_l (Z : M.Models ZF) {ω δ κ length family H τ}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κ δ)
    (ωsmall : M.mem ω κ) (small : M.mem length κ)
    (fn : Fn0_d length family H)
    (row : ∀ i A, Rd_entry_d i A H → M.MemberSubset A δ ∧ Oc_unbounded_d δ A)
    (closed : ∀ i A, Rd_entry_d i A H → ∀ α, M.mem α δ →
      M.IsCofinality I τ α → Oc_acc_d A α → M.mem α A) :
    ∃ D, Oc_club_d δ D ∧ ∀ α, M.mem α D → M.IsCofinality I τ α →
      ∀ i A, Rd_entry_d i A H → M.mem α A := by
  obtain ⟨D, club, acc⟩ := common_accumulation_club_l I Z hω hcf ωsmall small fn row
  exact ⟨D, club, fun α hD cfα i A iA =>
    closed i A iA α (club.1.1 α hD) cfα (acc α hD i A iA)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
