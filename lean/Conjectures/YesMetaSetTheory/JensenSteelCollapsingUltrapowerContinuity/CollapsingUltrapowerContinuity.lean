import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerContinuity.DerivedFinitePowerBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply

/-! # 派生扩张子超幂在坍塌 weasel 最大基数处的连续性

Jensen–Steel Claim 5.12 的序数比较。对 i(γ) 以下的任一元素，从同一
良基超幂的坍塌图读回处处 γ 值的有限支撑代表。测度一有界性给出较大
常值像，由原子 Łoś 及同一坍塌图读回真实隶属关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在源的背景共尾度段被原反射嵌入固定、且其源对这个长度的序列封闭时，
    γ 的实际像集在 i(γ) 中共尾。证明使用原超幂的有限支撑、常值图和坍塌图。 -/
theoremₛ js_collapsing_ultrapower_continuous_l
    {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d j : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (algebra : Sc_algebra_d N) (rud : Rd_closed_d N) (closed : Ec_closed_d ν N)
    (νκ : M.mem ν κ) (agree : Ea_subset_d ω μ X N)
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ) (family : Em_source_d ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j) (imageΓ : Rd_entry_d γ Γ j) :
    ∃ T, M.IsCofinalSubset T Γ ∧
      ∀ y, M.mem y T ↔ ∃ b, M.mem b γ ∧ Rd_entry_d b y j := by
  have certificate := actual
  obtain ⟨X', R', Y, S, J, O, models, P, p, maps, rel, q, b, C, W, i, e,
    codeX, codeY, system, limit, raw, collapse, bij, he, hi, constants, hj, comp⟩ := certificate
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeX.1 sourceCode.1
  have transY := actual.transitive_l Z codeY.1
  have γX := hj.1.1.input_mem_of_pairMember imageΓ
  have ΓY := hj.1.1.output_mem_of_pairMember imageΓ
  obtain ⟨H, γH, HΓ⟩ := (comp.2 γ Γ).mp imageΓ
  obtain ⟨u, a, G, f, D, _, fn, constant, fG, tag, uH⟩ := constants γ H γH
  have original : Ep_repr_d q a f H := ⟨u, G, tag, fG, uH⟩
  obtain ⟨_, n, hn, ha, D₀, space₀, fn₀⟩ := original.source_l Z family system limit
  have sameDomain := (fn.function_l source.transitive).domain_eq_l Z.1 fn₀
  subst D₀
  have collapseFn := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
  have above x (hx : M.mem x Γ) :
      ∃ β y, M.mem β γ ∧ Rd_entry_d β y j ∧ M.mem x y := by
    obtain ⟨E, _, Ex⟩ := bij.2 x (transY Γ ΓY x hx)
    have edge := (collapse.member_l collapseFn bij.1.2 Ex HΓ).mpr hx
    obtain ⟨m, a', D', g, hm, aJ, ha', space, gX, gg, value⟩ :=
      ep_repr_bounded_l Z source family system limit hn ha space₀ fn₀ constant original γX edge
    obtain ⟨U, aU⟩ := family.total m a' hm ha'
    obtain ⟨β, βγ, Q, hQU, bound⟩ := js_derived_finite_power_bound_l Z source
      Ntrans Vtrans emb crit πμ supports slotV derived algebra rud closed νκ agree
      cf γX hm ha' space aU gX gg
    have βX := source.transitive γ γX β βγ
    obtain ⟨H', HH', βH'⟩ := hi.1.1.2.2 β βX
    obtain ⟨y, _, H'y⟩ := he.1.1.2.2 H' HH'
    have βy := (comp.2 β y).mpr ⟨H', βH', H'y⟩
    obtain ⟨k, _, _, kconst, H'', krep, H''y⟩ :=
      ep_value_constant_l Z source family system limit constants comp hm aJ ha' space βX βy
    have filter := family.at_l Z.1 aU ha' space
    have below : Rd_entry_d E H'' W := (ep_repr_atoms_l Z family system limit aU value krep).2.mpr
      ⟨Q, hQU, fun s hs => by
        have sD := filter.base.bounds Q hQU s hs
        obtain ⟨v, vγ, sv⟩ := gg.2.1 s sD
        have vX := source.transitive γ γX v vγ
        exact ⟨v, vX, β, βX, sv, kconst s sD,
          (sourceCode.2 v β).mpr ⟨vX, βX, bound s v hs sv⟩⟩⟩
    exact ⟨β, y, βγ, βy, (collapse.member_l collapseFn bij.1.2 Ex H''y).mp below⟩
  have mapsBelow β y (hβ : M.mem β γ) (hβy : Rd_entry_d β y j) : M.mem y Γ :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega sourceCode codeY hj hβy imageΓ).mp hβ
  obtain ⟨s, seq⟩ := cf.hasCofinalSequence
  have limitΓ := (Smap_d.limit_l Z source.omega source.transitive transY sourceCode codeY hj imageΓ).mp
    seq.isLimitOrdinal
  obtainₛ T, read := ⟪y ∈ Γ | ∃ β ∈ γ, rd_entry0_sat_l(β, y, j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have image y : M.mem y T ↔ ∃ β, M.mem β γ ∧ Rd_entry_d β y j :=
    (read y).trans ⟨And.right, fun ⟨β, hβ, hβy⟩ => ⟨mapsBelow β y hβ hβy, β, hβ, hβy⟩⟩
  refine ⟨T, ⟨limitΓ, fun y hy => ((read y).mp hy).1, fun x => ?_⟩, image⟩
  constructor
  · intro hx
    obtain ⟨β, y, hβ, hβy, xy⟩ := above x hx
    exact ⟨y, (image y).mpr ⟨β, hβ, hβy⟩, xy⟩
  · rintro ⟨y, hy, xy⟩
    exact limitΓ.1.transitive y ((read y).mp hy).1 x xy

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
