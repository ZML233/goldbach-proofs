import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCutpoint
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderOrdinals

/-! # 切点对非空坐标纤维的闭性

在每个非空原纤维中选一个点，空纤维用固定坐标补齐。全函数的像按切点
条件落在截取界内，同时以有界初等性保留原关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theoremₛ je_cutpoint_fiber_closed_l (Z : M.Models ZF)
    {κ X lam Y j α : M.Domain} (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (olam : M.IsOrdinal lam) (cut : Je_cutpoint_d X κ lam j α) : Dj_closed_d lam j α := by
  intro R S i rs iα hit
  obtain_dep ⟨d, dk⟩ := s.witness_l Z (s.principal_l Z cut.1)
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .imp
      (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 4)))
      (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .imp (.existsMem _ (rd_entry0_delta_l ..)) (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => R), fun _ => κ⟩
  have sat a b : φ.denote ρ b a ↔
      ((∃ y, M.mem y κ ∧ Rd_entry_d a y R) → Rd_entry_d a b R) := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨f, fX, ff, choose⟩ := s.select φ ρ
    (Fin.cases (s.inject.1.input_mem_of_pairMember s.move) (fun _ => s.inject.1.input_mem_of_pairMember rs)) (by
      intro a _
      by_cases h : ∃ y, M.mem y κ ∧ Rd_entry_d a y R
      · obtain ⟨b, bk, ab⟩ := h
        exact ⟨b, bk, (sat a b).mpr fun _ => ab⟩
      · exact ⟨d, dk, (sat a d).mpr fun ex => (h ex).elim⟩)
  obtain_dep ⟨g, _, fg⟩ := s.inject.1.2.2 f fX
  let ψ : Formula 1 3 := Formula.forallMem .newest (Formula.forallMem (.bound 1)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 4))
      (.imp (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 2) .newest (.bound 4)))
        (rd_entry0_m (.bound 1) .newest (.bound 3)))))
  let τ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (τ a b c) ψ ↔
      ∀ x, M.mem x a → ∀ y, M.mem y a → Rd_entry_d x y c →
        (∃ z, M.mem z a ∧ Rd_entry_d x z b) → Rd_entry_d x y b := by
    simp only [ψ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1]
    rfl
  have abs := s.delta (p := ψ)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.imp (.existsMem _ (rd_entry0_delta_l ..)) (rd_entry0_delta_l ..)))))
    (by simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed])
    (τ κ R f) (τ lam S g) (Fin.cases s.move (Fin.cases rs (fun _ => fg)))
  have source := (read κ R f).mpr fun a _ b _ ab => (sat a b).mp (choose a b ab)
  have ilam := olam.transitive α cut.1 i iα
  obtain_dep ⟨v, vlam, iv⟩ := (s.function_l Z fg ff).2.1 i ilam
  exact ⟨v, cut.2 f fX ff g fg i iα v iv, (read lam S g).mp (abs.mp source) i ilam v vlam iv hit⟩

end YesMetaZFC.SetTheory.InnerModel
