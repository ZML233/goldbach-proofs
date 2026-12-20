import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickClubCofinality
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickFilter

/-! # 厚集滤子的共尾度 τ 基

在背景共尾度为 τ 的点上缩小每个 τ-闭无界见证。这样只需在这些点上
比较定义 4.15(b) 的临界点判据，就能识别全部厚集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 任意 τ-闭无界集的背景共尾度 τ 切片仍 τ-闭无界。 -/
theoremₛ js_tau_club_trace_l {ω δ κ τ C : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (club : Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) δ τ C) :
    ∃ S, Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) δ τ S ∧
      ∀ η, M.mem η S ↔ M.mem η C ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η := by
  obtainₛ family, singleton := ⟪{C}⟫
  obtainₛ G, function, edge := ⟪i ∈ ω ↦ B ∈ family | B = C⟫ using (kp_pair_l (ZF.modelsKP Z))
  have graph := fn0_of_function_l (ZF.modelsKP Z) function
  have entry i B (iB : Rd_entry_d i B G) : B = C :=
    (singleton B).mp (graph.bound_l iB).2
  obtain ⟨D, fullClub, contains⟩ :=
    tau_closed_family_contains_club_trace_l (kp_pair_l (ZF.modelsKP Z)) Z hω hcf ωκ ωκ graph
      (fun i B e => (entry i B e).symm ▸ ⟨club.1, club.2.1⟩)
      (fun i B e => (entry i B e).symm ▸ club.2.2)
  obtain ⟨V, readV, unboundedV, _⟩ :=
    tau_club_cofinality_trace_l (kp_pair_l (ZF.modelsKP Z)) Z hcf regular τκ fullClub
  obtain ⟨zero, _, zeroω⟩ := hω.1.1
  have zeroC : Rd_entry_d zero C G := (edge zero C).mpr ⟨zeroω, rfl⟩
  obtainₛ S, readS := ⟪η ∈ C | Formula.satisfies_isCofinality_iff(τ, η)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have sub : M.MemberSubset S C := fun η hη => ((readS η).mp hη).1
  refine ⟨S, ⟨fun η hη => club.1 η (sub η hη), ?_, ?_⟩, readS⟩
  · intro β βδ
    obtain ⟨η, ηV, βη⟩ := unboundedV β βδ
    obtain ⟨ηD, ηcf⟩ := (readV η).mp ηV
    exact ⟨η, (readS η).mpr ⟨contains η ηD ηcf zero C zeroC, ηcf⟩, βη⟩
  · intro η ηδ ηcf acc
    have accC : Oc_acc_d C η :=
      ⟨acc.1.imp (fun x h => ⟨h.1, sub x h.2⟩),
        fun β hβ => (acc.2 β hβ).imp (fun x h => ⟨h.1, h.2.1, sub x h.2.2⟩)⟩
    exact (readS η).mpr ⟨club.2.2 η ηδ ηcf accC, ηcf⟩

/-- 两个允许集在背景共尾度为 τ 的点上一致，就生成同一厚集族。 -/
theoremₛ js_thick_same_tau_trace_l {ω X δ κ τ A B : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ)
    (agree : ∀ η, M.mem η δ → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η → (M.mem η A ↔ M.mem η B))
    (Y : M.Domain) : Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ A Y ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ B Y := by
  have transfer {P Q : M.Domain}
      (side : ∀ η, M.mem η δ → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η → M.mem η P → M.mem η Q)
      (h : Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ P Y) : Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ Q Y := by
    obtain ⟨sub, C, ⟨club, allowed⟩, cy⟩ := h
    obtain ⟨S, trace, read⟩ := js_tau_club_trace_l Z hω hcf regular ωκ τκ club
    refine ⟨sub, S, ⟨trace, ?_⟩, fun η hη => cy η ((read η).mp hη).1⟩
    intro η hη
    obtain ⟨ηC, ηcf⟩ := (read η).mp hη
    exact side η (trace.1 η hη) ηcf (allowed η ηC)
  exact ⟨transfer (fun η hη cf => (agree η hη cf).mp),
    transfer (fun η hη cf => (agree η hη cf).mpr)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
