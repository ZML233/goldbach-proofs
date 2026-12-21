import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderShortCollapse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderClosure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPrincipal

/-! # 短超幂到长超幂的实际因子图

同一函数和短坐标分别在两个坍塌中求值。相等性和隶属都由同一原层测试
判定，这给出实际单射图和交换三角。短支撑中的共同坐标还能比较两边
的有界 Łoś 真值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
set_predicate Je_common_value_d / je_common_value_m (α G F H x y) in M using ext :=
  ⟪∃ f ∈ G, ∃ ξ ∈ α, Dj_realize_d(F, f, ξ, x) ∧ Dj_realize_d(H, f, ξ, y)⟫

namespace Dj_real_d

variable (Z : M.Models ZF)
variable {κ X lam α β Y j A G V F T H : M.Domain}
variable (short : Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F)
variable (long : Dj_real_d (ZF.modelsKP Z) κ X lam β Y j A G T H)
variable (sub : M.MemberSubset α β)

include short long sub in
theoremₛ support_factor_l :
    ∃ e, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T ∧
      (∀ x y, Rd_entry_d x y e ↔ Je_common_value_d α G F H x y) ∧
      ∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y') := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have kernel {x x' y y'} (xy : Je_common_value_d α G F H x y)
      (xy' : Je_common_value_d α G F H x' y') : x = x' ↔ y = y' := by
    obtain_dep ⟨f, fg, ξ, ξα, fx, fy⟩ := xy
    obtain_dep ⟨g, gg, η, ηα, gx, gy⟩ := xy'
    let a : Dj_term_m G α := ⟨f, ξ, fg, ξα⟩
    let b : Dj_term_m G α := ⟨g, η, gg, ηα⟩
    let a' : Dj_term_m G β := ⟨f, ξ, fg, sub ξ ξα⟩
    let b' : Dj_term_m G β := ⟨g, η, gg, sub η ηα⟩
    exact (short.eq_l Z (x := a) (y := b) fx gx).trans (long.eq_l Z (x := a') (y := b') fy gy).symm
  have bound {x y} (xy : Je_common_value_d α G F H x y) : M.mem x V ∧ M.mem y T := by
    obtain_dep ⟨f, fg, ξ, ξα, fx, fy⟩ := xy
    exact ⟨short.bound_l Z (x := ⟨f, ξ, fg, ξα⟩) fx,
      long.bound_l Z (x := ⟨f, ξ, fg, sub ξ ξα⟩) fy⟩
  obtainₛ e, fn, spec := ⟪x ∈ V ↦ y ∈ T | Je_common_value_d(α, G, F, H, x, y)⟫ using I
  case total =>
    intro x hx
    obtain_dep ⟨a, ax⟩ := short.onto_l Z hx
    let b : Dj_term_m G β := ⟨a.fn, a.pt, a.member, sub _ a.index⟩
    obtain_dep ⟨y, _, by'⟩ := long.value_l Z b
    exact ⟨y, a.fn, a.member, a.pt, a.index, ax, by'⟩
  case unique => exact fun _ _ _ _ xy xy' => (kernel xy xy').mp rfl
  have read x y : Rd_entry_d x y e ↔ Je_common_value_d α G F H x y :=
    (spec x y).trans ⟨And.right, fun h => ⟨(bound h).1, h⟩⟩
  refine ⟨e, ⟨fn, fun x x' y xy xy' => ((kernel ((read x y).mp xy) ((read x' y).mp xy')).mpr rfl)⟩, read, ?_⟩
  intro x x' y y' xy xy'
  obtain_dep ⟨f, fg, ξ, ξα, fx, fy⟩ := (read x y).mp xy
  obtain_dep ⟨g, gg, η, ηα, gx, gy⟩ := (read x' y').mp xy'
  let a : Dj_term_m G α := ⟨f, ξ, fg, ξα⟩
  let b : Dj_term_m G α := ⟨g, η, gg, ηα⟩
  let a' : Dj_term_m G β := ⟨f, ξ, fg, sub ξ ξα⟩
  let b' : Dj_term_m G β := ⟨g, η, gg, sub η ηα⟩
  exact (short.member_l Z (x := a) (y := b) fx gx).trans (long.member_l Z (x := a') (y := b') fy gy).symm

include long sub in
theoremₛ short_factor_l (nonempty : ∃ ξ, M.mem ξ α) (joint : Dj_directed_d κ α j) :
    ∃ V F e, Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T ∧
      (∀ x y, Rd_entry_d x y e ↔ Je_common_value_d α G F H x y) ∧
      ∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y') := by
  obtain_dep ⟨V, F, rel⟩ := long.restrict_support_l Z sub nonempty joint
  obtain_dep ⟨e, inj, read, mem⟩ := rel.support_factor_l Z long sub
  exact ⟨V, F, e, rel, inj, read, mem⟩

include long sub in
theoremₛ support_factor_principal_l {e p q : M.Domain}
    (read : ∀ x y, Rd_entry_d x y e ↔ Je_common_value_d α G F H x y)
    (src : Dj_principal_d κ α A G V F p) (dst : Dj_principal_d κ β A G T H q)
    {x u v} (xu : Rd_entry_d x u p) (xv : Rd_entry_d x v q) : Rd_entry_d u v e := by
  obtain_dep ⟨_, f, fg, const, ξ, ξα, fu⟩ := (src.2 x u).mp xu
  exact (read u v).mpr ⟨f, fg, ξ, ξα, fu, long.const_at_l Z dst (sub ξ ξα) fg const xv⟩

include short long sub in
theoremₛ support_factor_delta_l {e : M.Domain} {n} {φ : Formula 1 n}
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T)
    (read : ∀ x y, Rd_entry_d x y e ↔ Je_common_value_d α G F H x y)
    (choice : Dj_choice_d κ X G) (dp : φ.IsDelta0) (cp : φ.FreeClosed)
    (ρ σ : Env M n) (par : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) e) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  obtain_dep ⟨ξ, ξα, f, fg, old⟩ := short.common_l Z ρ.bound
    (fun i => inj.1.input_mem_of_pairMember (par i))
  have new i : Dj_realize_d H (f i) ξ (σ.bound i) := by
    let a : Dj_term_m G β := ⟨f i, ξ, fg i, sub ξ ξα⟩
    obtain_dep ⟨y, _, fy⟩ := long.value_l Z a
    have edge := (read (ρ.bound i) y).mpr ⟨f i, fg i, ξ, ξα, old i, fy⟩
    exact inj.1.1.2 _ _ _ edge (par i) ▸ fy
  have bot := short.los_l Z choice dp cp ξ ξα f fg ρ old
  have top := long.los_l Z choice dp cp ξ (sub ξ ξα) f fg σ new
  obtain_dep ⟨i, ik, lo, hi⟩ := short.realize_l Z
    (short.principal_l Z (short.sub ξ ξα)) (short.inter_l Z bot top)
  obtain_dep ⟨v, row⟩ := dj_point_coords_l (fun r => short.functions _ (fg r)) ik
  exact (lo v row).symm.trans (hi v row)

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
