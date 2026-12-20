import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.CertificationAssembly
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFactorOrdinals
import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.ExtenderPrincipalTrace

/-! # Stacking Lemma 5.1 的认证短扩张子及其嵌入

同一个短坍塌给出常值嵌入和到长坍塌的因子图。其被测限制是
全长认证扩张子的截取，交给真截点情形所需的初段识别。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对同一张实际短映射，限制被测域后取得 Claim 3 的截取认证。 -/
theoremₛ stacking_certified_principal_restriction_l
    {ω κ X lam α Y j A E G V F p d Full : M.Domain}
    (real : Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F)
    (main : Dj_principal_d κ α A G V F p) (choice : Dj_choice_d κ X G)
    (critical : Rd_entry_d κ α p)
    (dg : M.mem d G) (id : ∀ i v, Rd_entry_d i v d → i = v)
    (coords : ∀ ξ, M.mem ξ α → Dj_realize_d F d ξ ξ)
    (olam : M.IsOrdinal lam) (αlam : M.mem α lam)
    (cert : Stacking_collapse_cert_d Z ω κ lam lam A E Full)
    (rows : ∀ x v, Rd_entry_d x v Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t v ↔ M.mem t y ∧ M.mem t lam) :
    ∃ D H, (∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ) ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D ∧ Je_fragment_d α Full H ∧
      Stacking_collapse_cert_d Z ω κ lam α A E H := by
  obtain_dep ⟨C, shortCert, cRead⟩ := stacking_collapse_cert_truncate_l Z cert (.inr αlam)
  obtain_dep ⟨len, regular, closed, binary, χ, A₀, H₀, a, b, R, S, l,
    next, hH, trA, eA, edge, left, right, emb, closedA, measured, certRows⟩ := shortCert
  obtainₛ D, dom := ⟪x ∈ A | x ⊆ κ⟫ using (kp_pair_l (ZF.modelsKP Z))
  have domain x : M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ := dom x
  obtainₛ H, restriction := ⟪p ↾ D⟫ using (kp_pair_l (ZF.modelsKP Z))
  have cutRead {x z} (xz : Rd_entry_d x z C) :
      M.mem x D ∧ Rd_entry_d x z p := by
    obtain_dep ⟨v, xv, small⟩ := (cRead x z).mp xz
    obtain_dep ⟨hx, xκ, y, xy, large⟩ := (rows x v).mp xv
    obtain_dep ⟨u, _, xu⟩ := main.1.2.1 x hx
    have cut := real.principal_subset_cut_l Z main choice critical dg id coords xκ xu xy
    have trace t : M.mem t z ↔ M.mem t y ∧ M.mem t α := (small t).trans
      ⟨fun ⟨tv, tα⟩ => ⟨((large t).mp tv).1, tα⟩,
        fun ⟨ty, tα⟩ => ⟨(large t).mpr ⟨ty, olam.transitive α αlam t tα⟩, tα⟩⟩
    have eq := Z.1.eq_of_same_members u z fun t =>
      ((ra_cut_iff_l.mp cut) t).trans (trace t).symm
    exact ⟨(domain x).mpr ⟨hx, xκ⟩, eq ▸ xu⟩
  have same x z : Rd_entry_d x z H ↔ Rd_entry_d x z C := by
    refine (restriction.2 x z).trans ⟨?_, cutRead⟩
    rintro ⟨hx, xz⟩
    obtain ⟨hxA, xκ⟩ := (domain x).mp hx
    obtain_dep ⟨y, _, xy⟩ := emb.1.1.2.2 x (measured x hxA xκ)
    obtain ⟨v, iv⟩ := KP.intersection_exists_d (ZF.modelsKP Z) y α
    have xv := (certRows x v).mpr ⟨hxA, xκ, y, xy, iv⟩
    have eq := (fn0_function_l (ZF.modelsKP Z) main.1).1.2 x v z (cutRead xv).2 xz
    exact eq ▸ xv
  refine ⟨D, H, domain, restriction, ?_, ?_⟩
  · exact Je_fragment_d.of_entries_l Z.1 (fun p hp => restriction.1 p hp) (fun x z =>
      (same x z).trans ((cRead x z).trans (exists_congr fun y =>
        and_congr_right fun _ => ra_cut_iff_l.symm)))
  · exact ⟨len, regular, closed, binary, χ, A₀, H₀, a, b, R, S, l, next, hH,
      trA, eA, edge, left, right, emb, closedA, measured, fun x z =>
        (same x z).trans (certRows x z)⟩

/-- 真截点给出移动 κ 到 α 的短常值嵌入、长因子及实际的认证被测图。 -/
theoremₛ stacking_certified_cutpoint_factor_l
    {ω κ X lam α Y j A E G T L Full Q B : M.Domain} {P : M.Domain → Prop}
    (long : Dj_real_d (ZF.modelsKP Z) κ X lam lam Y j A G T L)
    (oκ : M.IsOrdinal κ) (olam : M.IsOrdinal lam)
    (cut : Je_cutpoint_d X κ lam j α) (above : M.mem κ α)
    (joint : Dj_directed_d κ α j) (choice : Dj_choice_d κ X G)
    (pool : Dj_stock_d κ A G P) (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (cover : P B) (atB : M.MemberSubset A B) (κA : M.mem κ A)
    (inside : M.MemberSubset κ A) (const : ∀ x, M.mem x A → P x)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x j)
    (cert : Stacking_collapse_cert_d Z ω κ lam lam A E Full)
    (rows : ∀ x v, Rd_entry_d x v Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t v ↔ M.mem t y ∧ M.mem t lam) :
    ∃ V F e p q D H, Dj_real_d (ZF.modelsKP Z) κ X lam α Y j A G V F ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T ∧
      Dj_principal_d κ α A G V F p ∧ Dj_principal_d κ lam A G T L q ∧
      (∀ x u v, Rd_entry_d x u p → Rd_entry_d x v q → Rd_entry_d u v e) ∧
      (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ e) ∧ Rd_entry_d α lam e ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p A V ∧ Rd_entry_d κ α p ∧
      (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ p) ∧
      (∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ (ρ σ : Env M n),
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
      (∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ) ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D ∧ Je_fragment_d α Full H ∧
      Stacking_collapse_cert_d Z ω κ lam α A E H := by
  have oα := olam.mem cut.1
  have sub := olam.transitive α cut.1
  have close := je_cutpoint_fiber_closed_l Z long.toDj_ext_d.toDj_frame_d olam cut
  obtain_dep ⟨V, F, e, short, eInj, eRead, _⟩ :=
    long.short_factor_l Z sub ⟨κ, above⟩ joint
  obtain_dep ⟨d, dg, id⟩ := pool.identity_l Z inside
  have coords := short.coordinates_l Z pool sq cq full close dg id oκ oα
  have constants x (hx : M.mem x A) := pool.constant_l Z cover atB (const x hx) hx
  obtain_dep ⟨p, src⟩ := short.principal_map_l Z constants
  obtain_dep ⟨q, dst⟩ := long.principal_map_l Z constants
  obtain_dep ⟨u, _, κu⟩ := src.1.2.1 κ κA
  obtain_dep ⟨f, fg, fc⟩ := constants κ κA
  have fu := short.const_at_l Z src above fg fc κu
  have same := short.constant_critical_value_l Z dg id fg fc coords pool sq cq full close above fu
  have critical : Rd_entry_d κ α p := same ▸ κu
  have fixes ξ (ξκ : M.mem ξ κ) : Rd_entry_d ξ ξ p := by
    obtain_dep ⟨v, _, ξv⟩ := src.1.2.1 ξ (inside ξ ξκ)
    have trace := short.principal_subset_cut_l Z src choice critical dg id coords
      (oκ.transitive ξ ξκ) ξv (fixed ξ ξκ)
    have eq := Z.1.eq_of_same_members v ξ fun t =>
      ((ra_cut_iff_l.mp trace) t).trans ⟨And.left, fun h =>
        ⟨h, oα.transitive κ above t (oκ.transitive ξ ξκ t h)⟩⟩
    exact eq ▸ ξv
  obtain_dep ⟨eFixed, eMove⟩ := short.support_factor_ordinals_l Z long eRead pool sq cq full
    cover atB κA inside oκ oα olam close
  obtain_dep ⟨D, H, dom, restriction, fragment, shortCert⟩ :=
    stacking_certified_principal_restriction_l Z short src choice critical dg id coords olam cut.1 cert rows
  exact ⟨V, F, e, p, q, D, H, short, eInj, src, dst,
    fun _ _ _ xu xv => long.support_factor_principal_l Z sub eRead src dst xu xv,
    eFixed, eMove, short.principal_inj_l Z src, critical, fixes,
    fun dp cp ρ σ par => short.principal_delta_l Z src choice dp cp ρ σ par,
    dom, restriction, fragment, shortCert⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
