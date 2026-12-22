import Conjectures.YesMetaSetTheory.StackingRegularCoveringComparisonStage.RegularHullTraceClub
import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! # Stacking 3.4 的严格比较阶段

在原壳截迹的固定点、原 Kᶜ 基数的 club 与局部比较 club 的对角交中
取 β。额外取原允许阶段的累积点，使真实的早期比较阶段在 β 内共尾。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- Stacking 3.4 第一次挑 β。原 Kᶜ 基数点和各局部比较 club 已经收成集合。
    从两个较小的不可数正则基数避开 η，再产生供同一坍塌下选行使用的共尾 α 集。 -/
theoremₛ stacking_regular_covering_comparison_stage_l
    {ω γ c T R seed B Q towerGraph η μ₀ μ₁ cardinalClub P localClubs : M.Domain}
    (hw : M.IsOmega ω) (wγ : M.mem ω γ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (wo : M.mem ω μ₀) (m₀ : M.mem μ₀ γ) (m₁ : M.mem μ₁ γ) (step : M.mem μ₀ μ₁)
    (reg₀ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) μ₀) (reg₁ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) μ₁)
    (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ c T R seed B Q towerGraph)
    (cardinals : Oc_club_d γ cardinalClub) (localFn : Fn0_d γ P localClubs)
    (localClub : ∀ i A, Rd_entry_d i A localClubs → Oc_club_d γ A) :
    ∃ β Xβ ν allowed, M.mem β γ ∧ M.mem β cardinalClub ∧ Rd_entry_d β Xβ towerGraph ∧
      M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν β ∧ M.mem ω ν ∧ ν ≠ η ∧
      (∀ x, M.mem x β ↔ M.mem x γ ∧ M.mem x Xβ) ∧
      M.IsCofinalSubset allowed β ∧
      (∀ a, M.mem a allowed →
        M.mem a cardinalClub ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) μ₀ a ∧
        ∀ X, Rd_entry_d a X towerGraph → ∀ x, M.mem x a ↔ M.mem x γ ∧ M.mem x X) ∧
      ∀ a A, M.mem a β → Rd_entry_d a A localClubs → M.mem β A := by
  let oγ := reg.isCardinal.1
  obtain_dep ⟨_, F, _, _, _, _, fixedClub, fixed⟩ := stacking_regular_hull_trace_club_l (ZFC.models_zf_l C) hw wγ reg tower
  obtain_dep ⟨D, dClub, dRead⟩ := oc_inter_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw wγ reg fixedClub cardinals
  obtainₛ E, eRead := ⟪a ∈ D | Formula.satisfies_isCofinality_iff(μ₀, a)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have eSub : M.MemberSubset E γ := fun a ea => dClub.1.1 a ((eRead a).mp ea).1
  have eUnbounded : Oc_unbounded_d γ E := by
    intro b bγ
    obtain_dep ⟨U, uClub, uRead⟩ := oc_tail_club_l (ZF.modelsKP (ZFC.models_zf_l C)) reg.isLimitOrdinal bγ
    obtain_dep ⟨V, vClub, vRead⟩ := oc_inter_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw wγ reg dClub uClub
    obtain_dep ⟨a, aV, cf⟩ := oc_club_cf_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C reg reg₀ m₀ vClub
    obtain ⟨aD, aU⟩ := (vRead a).mp aV
    exact ⟨a, (eRead a).mpr ⟨aD, cf⟩, ((uRead a).mp aU).2⟩
  obtainₛ A, aRead := ⟪b ∈ γ | Oc_acc_d(E, b)⟫
  have aClub : Oc_club_d γ A := by
    refine ⟨⟨fun b hb => ((aRead b).mp hb).1, ?_⟩, ?_⟩
    · intro b bγ acc
      have step (x : M.Domain) (xb : M.mem x b) : ∃ t, M.mem t b ∧ M.mem x t ∧ M.mem t E := by
        obtain ⟨a, ab, xa, aA⟩ := acc.2 x xb
        obtain ⟨t, ta, xt, tE⟩ := ((aRead a).mp aA).2.2 x xa
        exact ⟨t, (oγ.mem bγ).transitive a ab t ta, xt, tE⟩
      obtain ⟨a, ab, aA⟩ := acc.1
      obtain ⟨t, ta, tE⟩ := ((aRead a).mp aA).2.1
      exact (aRead b).mpr ⟨bγ, ⟨t, (oγ.mem bγ).transitive a ab t ta, tE⟩, step⟩
    · intro x xγ
      obtain_dep ⟨b, bγ, xb, acc, _⟩ :=
        oc_common_acc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw wγ reg eSub eSub eUnbounded eUnbounded xγ
      exact ⟨b, (aRead b).mpr ⟨bγ, acc⟩, xb⟩
  obtain_dep ⟨D₁, d₁Club, d₁Read⟩ := oc_inter_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw wγ reg dClub aClub
  obtain_dep ⟨G, diagonals, diagonalRead⟩ := oc_diagonal_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw wγ reg localFn localClub
  obtain_dep ⟨D₂, d₂Club, d₂Read⟩ := oc_inter_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw wγ reg d₁Club diagonals
  have pick : ∃ ν, M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν ∧ M.mem ω ν ∧ M.mem ν γ ∧ ν ≠ η := by
    by_cases eq : μ₀ = η
    · refine ⟨μ₁, reg₁, (oγ.mem m₁).transitive μ₀ step ω wo, m₁, ?_⟩
      intro eq'
      exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) μ₀ ((eq'.trans eq.symm) ▸ step)
    · exact ⟨μ₀, reg₀, wo, m₀, eq⟩
  obtain ⟨ν, regν, wν, nγ, different⟩ := pick
  obtain_dep ⟨β, βd₂, cf⟩ := oc_club_cf_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C reg regν nγ d₂Club
  obtain ⟨βd₁, βG⟩ := (d₂Read β).mp βd₂
  obtain ⟨βD, βA⟩ := (d₁Read β).mp βd₁
  obtain ⟨βF, βCard⟩ := (dRead β).mp βD
  have βγ := dClub.1.1 β βD
  obtain ⟨Xβ, _, atβ⟩ := tower.function.2.2 β βγ
  obtainₛ allowed, allowedRead := ⟪a ∈ β | a ∈ E⟫
  have acc := ((aRead β).mp βA).2
  have limβ := acc.limit_l (oγ.mem βγ)
  have cofinal : M.IsCofinalSubset allowed β := by
    refine ⟨limβ, fun a ha => ((allowedRead a).mp ha).1, fun x => ⟨?_, ?_⟩⟩
    · intro xβ
      obtain ⟨a, aβ, xa, aE⟩ := acc.2 x xβ
      exact ⟨a, (allowedRead a).mpr ⟨aβ, aE⟩, xa⟩
    · rintro ⟨a, aa, xa⟩
      exact limβ.1.transitive a ((allowedRead a).mp aa).1 x xa
  refine ⟨β, Xβ, ν, allowed, βγ, βCard, atβ, cf, wν, different, fixed β Xβ βF atβ, cofinal, ?_, ?_⟩
  · intro a aa
    obtain ⟨aD, acf⟩ := (eRead a).mp ((allowedRead a).mp aa).2
    obtain ⟨aF, aCard⟩ := (dRead a).mp aD
    exact ⟨aCard, acf, fun X aX => fixed a X aF aX⟩
  · exact ((diagonalRead β).mp βG).2

end YesMetaZFC.SetTheory.InnerModel.Stacking
