import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.ExtenderPredicate
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPrincipal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMapElementarity

/-! # 扩张子主嵌入搬运局部谓词迹

在同一坐标比较任意代表与两个常值代表，读出初等嵌入对源迹的像。
由局部谓词迹及纯有界初等性取得带谓词的有界图。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

namespace Dj_real_d
variable (Z : M.Models ZF) {κ X θ δ Y j A G T F P B p : M.Domain}
variable (s : Dj_real_d (ZF.modelsKP Z) κ X θ δ Y j A G T F)
variable (main : Dj_principal_d κ δ A G T F p)
include s main

private theoremₛ principal_point_mem_l
    {a : Dj_term_m G δ} {x U V : M.Domain}
    (ax : a.value F x) (uv : Rd_entry_d U V p) :
    Dj_at_seed_d j a.pt (fun i => ∀ v, Rd_entry_d i v a.fn → (M.mem v U ↔ M.mem x V)) := by
  obtain_dep ⟨_, g, gg, constant, _, _, _⟩ := (main.2 U V).mp uv
  let b : Dj_term_m G δ := ⟨g, a.pt, gg, a.index⟩
  have bv : b.value F V := s.const_at_l Z main a.index gg constant uv
  have hit := s.simultaneous_l Z (x := a) (y := b) a.index rfl rfl (s.member _ _ a.member gg)
  have read := s.member_l Z (x := a) (y := b) ax bv
  refine hit.mono_l fun i test v iv => ?_
  have ik := ((s.functions _ a.member).bound_l iv).1
  exact (test v U iv (constant i ik)).trans read.symm

/-- 主嵌入的源迹常值像等于目标的诱导谓词在对应界上的实际截迹。 -/
theoremₛ principal_predicate_cut_l (traces : Dj_ext_pred_traces_d κ X G P)
    (marked : Dj_ext_predicate_d δ G T F j P B)
    {U V C D : M.Domain} (uv : Rd_entry_d U V p) (cd : Rd_entry_d C D p)
    (cut : Ra_cut_d P U C) : Ra_cut_d B V D := by
  have frame := s.toDj_ext_d.toDj_frame_d
  have tr := s.trans_l Z
  have map := (s.principal_inj_l Z main).1
  have point x (xt : M.mem x T) : M.mem x D ↔ M.mem x V ∧ M.mem x B := by
    obtain_dep ⟨a, ax⟩ := s.onto_l Z xt
    have lower := s.principal_point_mem_l Z main ax uv
    have slice := s.principal_point_mem_l Z main ax cd
    have pred := s.predicate_point_l Z traces marked (a := a) ax
    obtain_dep ⟨i, ik, ⟨hu, hc⟩, hb⟩ := frame.realize_l Z
      (frame.principal_l Z (s.sub _ a.index)) (frame.inter_l Z (frame.inter_l Z lower slice) pred)
    obtain_dep ⟨v, _, iv⟩ := (s.functions _ a.member).2.1 i ik
    exact (hc v iv).symm.trans (((ra_cut_iff_l.mp cut) v).trans (and_congr (hu v iv) (hb v iv)))
  refine ra_cut_iff_l.mpr fun x => ⟨?_, ?_⟩
  · intro hx
    exact (point x (tr D (map.output_mem_of_pairMember cd) x hx)).mp hx
  · intro hx
    exact (point x (tr V (map.output_mem_of_pairMember uv) x hx.1)).mpr hx

/-- 若原层是相对 Jensen 层，主嵌入保持诱导谓词语言的 Σ₀ 真值。 -/
theoremₛ principal_predicate_s0_l (traces : Dj_ext_pred_traces_d κ X G P)
    (marked : Dj_ext_predicate_d δ G T F j P B)
    (choice : Dj_choice_d κ X G) {a c R d S : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d P a A)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A P R)
    (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d T B S) :
    Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S p src.1 dst.1 := by
  let k := ZF.modelsKP Z
  have checks : Ra_fin_map_d k A P T B p := by
    refine ⟨s.principal_inj_l Z main, ?_, ?_, ?_, ?_⟩
    · intro x y u v xu yv
      let ρ (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
      have h := s.principal_delta_l Z main choice (φ := .mem .newest (.bound 1))
        (.mem ..) (by simp [Definitional.Formula.FreeClosed])
        (ρ x y) (ρ u v) (Fin.cases xu (fun _ => yv))
      rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff] at h
      exact h
    · intro x y xy tx
      let φ := Formula.isTransitive (.newest : Term 1)
      let ρ (t : M.Domain) : Env M 1 := ⟨fun _ => t, fun _ => t⟩
      have h := s.principal_delta_l Z main choice (φ := φ)
        (Formula.isTransitive_delta0 _) (Formula.isTransitive_freeClosed _ rfl)
        (ρ x) (ρ y) (fun _ => xy)
      exact (Formula.satisfies_isTransitive_iff ..).mp
        (h.mp ((Formula.satisfies_isTransitive_iff ..).mpr tx))
    · exact fun uv cd cut => s.principal_predicate_cut_l Z main traces marked uv cd cut
    · intro r a b c d u v w z au bv cw dz hd
      let ρ (a b c d : M.Domain) : Env M 4 :=
        ⟨Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))), fun _ => a⟩
      let φ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
      have read a b c d : Formula.satisfies (ρ a b c d) φ ↔ Rd_fun_d r a b c d :=
        rd_graph_sat_l k ..
      have h := s.principal_delta_l Z main choice (φ := φ)
        (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
        (ρ a b c d) (ρ u v w z) (Fin.cases au (Fin.cases bv (Fin.cases cw (fun _ => dz))))
      exact (read u v w z).mp (h.mp ((read a b c d).mpr hd))
  exact checks.s0_l Z ⟨a, oa, lev⟩ (s.trans_l Z) src dst

end Dj_real_d
end YesMetaZFC.SetTheory.InnerModel
