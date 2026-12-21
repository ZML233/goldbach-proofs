import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCutpoint
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderTerms

/-! # 切点以下的共同投影

对角编号函数群像提供一个不小于共同投影源的序数。该函数在切点以下取值，
所以由有界初等性得到的投影源也仍在切点以下。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
set_predicate Je_coordinate_bound_d / je_coordinate_bound_m (d p q h) in M using ext :=
  ⟪∀ i ∈ d, ∃ b ∈ d, rd_entry0_sat_l(i,b,h) ∧
    (∀ x ∈ d, ∀ y ∈ d,
      (x ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(x,i)) →
      (y ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(y,i)) →
      ∃ t ∈ d, (t ∈ b ∨ Formula.satisfies_extensionalEq_iff_eq(t,b)) ∧
        rd_entry0_sat_l(t,x,p) ∧ rd_entry0_sat_l(t,y,q))⟫

private theoremₛ je_coordinate_bound_delta_l {n} (d p q h : Term n) :
    (je_coordinate_bound_m d p q h).IsDelta0 := by
  refine .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) ?_))
  refine .forallMem _ (.forallMem _ (.imp (.disj (.mem ..) (.atom ..)) ?_))
  refine .imp (.disj (.mem ..) (.atom ..)) (.existsMem _ (.conj (.disj (.mem ..) (.atom ..)) ?_))
  exact .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

/-- 截取界对源层 κ 到 κ 的函数闭合，故任意两枚短坐标有短的共同投影源。 -/
theoremₛ je_cutpoint_directed_l (Z : M.Models ZF) {κ X lam Y j α p q h : M.Domain}
    (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (olam : M.IsOrdinal lam) (cut : Je_cutpoint_d X κ lam j α)
    (px : M.mem p X) (qx : M.mem q X) (hx : M.mem h X)
    (fp : Fn0_d κ κ p) (fq : Fn0_d κ κ q) (fh : Fn0_d κ κ h)
    (bounds : Je_coordinate_bound_d κ p q h) : Dj_directed_d κ α j := by
  obtain_dep ⟨P, _, pp⟩ := s.inject.1.2.2 p px
  obtain_dep ⟨Q, _, qq⟩ := s.inject.1.2.2 q qx
  obtain_dep ⟨H, _, hh⟩ := s.inject.1.2.2 h hx
  let φ : Formula 1 4 := je_coordinate_bound_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  let ρ (d p q h : M.Domain) : Env M 4 :=
    ⟨Fin.cases d (Fin.cases p (Fin.cases q (fun _ => h))), fun _ => d⟩
  have read d p q h : Formula.satisfies (ρ d p q h) φ ↔ Je_coordinate_bound_d d p q h := by
    simp only [φ, je_coordinate_bound_sat_l Z.1] <;> rfl
  have move := s.delta (p := φ) (je_coordinate_bound_delta_l ..)
    (je_coordinate_bound_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (ρ κ p q h) (ρ lam P Q H) (Fin.cases s.move (Fin.cases pp (Fin.cases qq (fun _ => hh))))
  have target := (read lam P Q H).mp (move.mp ((read κ p q h).mpr bounds))
  intro ξ η ξα ηα
  have oα := olam.mem cut.1
  have ξl := olam.transitive α cut.1 ξ ξα
  have ηl := olam.transitive α cut.1 η ηα
  obtain_dep ⟨i, imax⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 oα ξα ηα
  have iα := imax.mem ξα ηα
  obtain_dep ⟨b, _, ib, all⟩ := target i (olam.transitive α cut.1 i iα)
  have bα := cut.2 h hx fh H hh i iα b ib
  obtain_dep ⟨t, _, tb, tξ, tη⟩ := all ξ ξl η ηl imax.left_mem_or_eq imax.right_mem_or_eq
  have tα := tb.elim (oα.transitive b bα t) (fun eq => eq.symm ▸ bα)
  exact ⟨t, p, q, tα, ⟨fp, P, pp, tξ⟩, ⟨fq, Q, qq, tη⟩⟩

end YesMetaZFC.SetTheory.InnerModel
