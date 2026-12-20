import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderRead
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFragment

/-! # 短超幂常值嵌入的被测子集

把源子集与指标序数组成二元矩阵。原嵌入将该矩阵送到对应的
乘积，因而短支撑上的恒等代表逐点读出截取后的成员关系。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ je_product_entry_l (k : M.Models KP) {D B R a b : M.Domain}
    (prod : Rd_fun_d .prod D B D R) (hb : M.mem b B) :
    Rd_entry_d a b R ↔ M.mem a D := by
  constructor
  · rintro ⟨r, pair, hr⟩
    obtain ⟨x, y, hx, _, tag⟩ := (prod r).mp hr
    exact (kpair_injective_l M pair tag).1.symm ▸ hx
  · intro ha
    obtain ⟨r, pair⟩ := (kp_pair_l k).total a b
    exact ⟨r, pair, (prod r).mpr ⟨a, b, ha, hb, pair⟩⟩

namespace Dj_real_d

/-- 在被测子集上，短超幂的常值像是原嵌入像与短支撑的交。 -/
theoremₛ principal_subset_cut_l (Z : M.Models ZF)
    {κ X lam α Y j A G V F p d x u y : M.Domain}
    (real : Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F)
    (main : Dj_principal_d κ α A G V F p)
    (choice : Dj_choice_d κ X G) (critical : Rd_entry_d κ α p)
    (dg : M.mem d G) (id : ∀ i v, Rd_entry_d i v d → i = v)
    (coords : ∀ ξ, M.mem ξ α → Dj_realize_d F d ξ ξ)
    (sub : M.MemberSubset x κ) (xu : Rd_entry_d x u p) (xy : Rd_entry_d x y j) :
    Ra_cut_d α y u := by
  let k := ZF.modelsKP Z
  let ψ := Formula.subset (.bound 0 : Term 2) (.bound 1)
  let σ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have subset a b : Formula.satisfies (σ a b) ψ ↔ M.MemberSubset a b := by
    simp only [ψ, Formula.satisfies_subset_iff] <;> rfl
  have shift := real.principal_delta_l Z main choice (φ := ψ)
    (show ψ.IsDelta0 by unfold ψ Formula.subset; exact .atom ..)
    ((Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩)
    (σ x κ) (σ u α) (Fin.cases xu (fun _ => critical))
  have uα := (subset u α).mp (shift.mp ((subset x κ).mpr sub))
  have fn := real.inject.1
  have xX := fn.input_mem_of_pairMember xy
  have κX := fn.input_mem_of_pairMember real.move
  obtain_dep ⟨P, pX, prod⟩ := real.closed.exists_l k .prod xX κX xX
  obtain_dep ⟨Q, _, pq⟩ := fn.2.2 P pX
  let φ := rd_graph_m .prod (.bound 0 : Term 3) (.bound 1) (.bound 0) (.bound 2)
  let ρ (a b c : M.Domain) : Env M 3 :=
    ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔ Rd_fun_d .prod a b a c := by
    simp only [φ, rd_graph_sat_l k] <;> rfl
  have transfer := real.delta (p := φ) (rd_graph_delta_l ..)
    (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ x κ P) (ρ y lam Q) (Fin.cases xy (Fin.cases real.move (fun _ => pq)))
  have image := (read y lam Q).mp (transfer.mp ((read x κ P).mpr prod))
  obtain_dep ⟨_, f, fg, constant, _, _, _⟩ := (main.2 x u).mp xu
  have value {ξ} (ξα : M.mem ξ α) : M.mem ξ u ↔ M.mem ξ y := by
    let a : Dj_term_m G α := ⟨d, ξ, dg, ξα⟩
    let b : Dj_term_m G α := ⟨f, ξ, fg, ξα⟩
    have fu := real.const_at_l Z main ξα fg constant xu
    have matrix := real.matrix_l Z (x := a) (y := b) (coords ξ ξα) fu pq (by
      intro i l v w iv lw
      have lκ := ((real.functions _ fg).bound_l lw).1
      have wx := (fn0_function_l k (real.functions _ fg)).1.2 l w x lw (constant l lκ)
      rw [← id i v iv, wx]
      exact je_product_entry_l k prod lκ)
    exact matrix.trans (je_product_entry_l k image (real.sub ξ ξα))
  exact ra_cut_iff_l.mpr fun ξ => ⟨fun ξu => ⟨(value (uα ξ ξu)).mp ξu, uα ξ ξu⟩,
    fun ⟨ξy, ξα⟩ => (value ξα).mpr ξy⟩

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
