import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularCertificationFragment
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFactorOrdinals
import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.ExtenderPrincipalTrace

/-! # 引理 2.12 的实际短主图与坍塌认证

局部算子截在原折叠栈高度 `lam`，而其原逆坍塌把 `κ` 送到 `γ`。
在 `α ≤ lam` 处把实际短超幂主图限制到原被测域，所得图恰为原算子
的认证截取。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在原算子的同一个定义域内，短主图的限制等于实际认证片段。 -/
theoremₛ stacking_regular_certified_principal_restriction_l
    {ω κ X γ lam α Y j A E G V F p d Full D U : M.Domain}
    (real : Dj_real_d (ZF.modelsKP Z) κ X γ α Y j A G V F)
    (main : Dj_principal_d κ α A G V F p) (choice : Dj_choice_d κ X G)
    (critical : Rd_entry_d κ α p)
    (dg : M.mem d G) (id : ∀ i v, Rd_entry_d i v d → i = v)
    (coords : ∀ ξ, M.mem ξ α → Dj_realize_d F d ξ ξ)
    (short : α = lam ∨ M.mem α lam)
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ lam A E Full)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Full D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x v, Rd_entry_d x v Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t v ↔ M.mem t y ∧ M.mem t lam) :
    ∃ H, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D ∧ Je_fragment_d α Full H ∧
      Stacking_collapse_cert_2_2_d Z ω κ γ α A E H := by
  have oγ := cert.2.1.isCardinal.1
  have olam : M.IsOrdinal lam := cert.1.elim
    (fun eq => eq.symm ▸ oγ) (fun lt => oγ.mem lt)
  have sub : M.MemberSubset α lam := short.elim
    (fun eq => eq ▸ fun _ h => h) (fun lt => olam.transitive α lt)
  obtain_dep ⟨C, frag, shortCert⟩ := stacking_collapse_cert_2_2_truncate_l Z cert graph short
  have trace := stacking_collapse_fragment_rows_l Z sub frag rows
  obtainₛ H, restriction := ⟪p ↾ D⟫ using (kp_pair_l (ZF.modelsKP Z))
  have asPrincipal {x z} (xz : Rd_entry_d x z C) : M.mem x D ∧ Rd_entry_d x z p := by
    obtain_dep ⟨xA, xκ, y, xy, yz⟩ := (trace x z).mp xz
    obtain_dep ⟨u, _, xu⟩ := main.1.2.1 x xA
    have yu := real.principal_subset_cut_l Z main choice critical dg id coords xκ xu xy
    have eq := ra_cut_unique_l Z.1 yu yz
    exact ⟨(domain x).mpr ⟨xA, xκ⟩, eq ▸ xu⟩
  have same x z : Rd_entry_d x z H ↔ Rd_entry_d x z C := by
    refine (restriction.2 x z).trans ⟨?_, asPrincipal⟩
    rintro ⟨xD, xz⟩
    obtain_dep ⟨y, _, xy⟩ := graph.2.2 x xD
    obtain_dep ⟨v, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) α y
    have xv : Rd_entry_d x v C := (frag.entry_l (ZF.modelsKP Z)).mpr ⟨y, xy, cut⟩
    have eq := (fn0_function_l (ZF.modelsKP Z) main.1).1.2 x v z (asPrincipal xv).2 xz
    exact eq ▸ xv
  have hfrag : Je_fragment_d α Full H :=
    Je_fragment_d.of_entries_l Z.1 (fun p hp => restriction.1 p hp)
      (fun x z => (same x z).trans (frag.entry_l (ZF.modelsKP Z)))
  exact ⟨H, restriction, hfrag, Je_fragment_d.unique_l Z.1 frag hfrag ▸ shortCert⟩

/-- 从同一原长坍塌得到实际短、长主图及因子，并认证短主图的被测限制。 -/
theoremₛ stacking_regular_certified_cutpoint_factor_l
    {ω κ X γ lam α Y j A E G T L Full D U Q B : M.Domain} {P : M.Domain → Prop}
    (long : Dj_real_d (ZF.modelsKP Z) κ X γ γ Y j A G T L) (oκ : M.IsOrdinal κ)
    (cut : Je_cutpoint_d X κ γ j α) (above : M.mem κ α)
    (joint : Dj_directed_d κ α j) (choice : Dj_choice_d κ X G)
    (pool : Dj_stock_d κ A G P) (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (cover : P B) (atB : M.MemberSubset A B) (κA : M.mem κ A)
    (inside : M.MemberSubset κ A) (const : ∀ x, M.mem x A → P x)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x j)
    (bound : α = lam ∨ M.mem α lam)
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ lam A E Full)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Full D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x v, Rd_entry_d x v Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t v ↔ M.mem t y ∧ M.mem t lam) :
    ∃ V F e p q H, Dj_real_d (ZF.modelsKP Z) κ X γ α Y j A G V F ∧
      Dj_principal_d κ α A G V F p ∧ Dj_principal_d κ γ A G T L q ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T ∧
      (∀ x y, Rd_entry_d x y e ↔ Je_common_value_d α G F L x y) ∧
      (∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
      (∀ x u v, Rd_entry_d x u p → Rd_entry_d x v q → Rd_entry_d u v e) ∧
      (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ e) ∧ Rd_entry_d α γ e ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p A V ∧ Rd_entry_d κ α p ∧
      (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ p) ∧
      (∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ (ρ σ : Env M n),
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D ∧ Je_fragment_d α Full H ∧
      Stacking_collapse_cert_2_2_d Z ω κ γ α A E H := by
  have oγ := cert.2.1.isCardinal.1
  have oα := oγ.mem cut.1
  have sub := oγ.transitive α cut.1
  have close := je_cutpoint_fiber_closed_l Z long.toDj_ext_d.toDj_frame_d oγ cut
  obtain_dep ⟨V, F, e, short, eInj, eRead, eMem⟩ :=
    long.short_factor_l Z sub ⟨κ, above⟩ joint
  obtain_dep ⟨d, dg, id⟩ := pool.identity_l Z inside
  have coords := short.coordinates_l Z pool sq cq full close dg id oκ oα
  have constants x (hx : M.mem x A) := pool.constant_l Z cover atB (const x hx) hx
  obtain_dep ⟨p, src⟩ := short.principal_map_l Z constants
  obtain_dep ⟨q, dst⟩ := long.principal_map_l Z constants
  obtain_dep ⟨u, _, κu⟩ := src.1.2.1 κ κA
  obtain_dep ⟨f, fg, fc⟩ := constants κ κA
  have fu := short.const_at_l Z src above fg fc κu
  have eq := short.constant_critical_value_l Z dg id fg fc coords pool sq cq full close above fu
  have critical : Rd_entry_d κ α p := eq ▸ κu
  have fixes ξ (ξκ : M.mem ξ κ) : Rd_entry_d ξ ξ p := by
    obtain_dep ⟨v, _, ξv⟩ := src.1.2.1 ξ (inside ξ ξκ)
    have trace := short.principal_subset_cut_l Z src choice critical dg id coords
      (oκ.transitive ξ ξκ) ξv (fixed ξ ξκ)
    have eq := Z.1.eq_of_same_members v ξ fun t =>
      (ra_cut_iff_l.mp trace t).trans ⟨And.left, fun h =>
        ⟨h, oα.transitive κ above t (oκ.transitive ξ ξκ t h)⟩⟩
    exact eq ▸ ξv
  obtain_dep ⟨eFixed, eMove⟩ := short.support_factor_ordinals_l Z long eRead pool sq cq full
    cover atB κA inside oκ oα oγ close
  obtain_dep ⟨H, restriction, fragment, shortCert⟩ :=
    stacking_regular_certified_principal_restriction_l Z short src choice critical dg id coords
      bound cert graph domain rows
  exact ⟨V, F, e, p, q, H, short, src, dst, eInj, eRead, eMem,
    fun _ _ _ xu xv => long.support_factor_principal_l Z sub eRead src dst xu xv,
    eFixed, eMove, short.principal_inj_l Z src, critical, fixes,
    fun dp cp ρ σ par => short.principal_delta_l Z src choice dp cp ρ σ par,
    restriction, fragment, shortCert⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
