import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularCriticalCoordinates
import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularCollapseRealization
import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularCertifiedCutpointRestriction

/-! # 最早真切点的短嵌入与原目标上的因子

对原全长代表族取短支撑。短主图在原被测域上的限制等于选中的
缺失片段。把两个超幂间的因子与实际求值图的因子复合，得到进入
原目标的有界初等图，其临界点正是这一切点。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一原限制图的短因子化，采用给定最早真切点选出的实际被测片段。 -/
theoremₛ stacking_regular_realize_selected_cutpoint_l
    {ω κ γ α A B j a E EC Full D U H : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ γ A B j) (hw : M.IsOmega ω)
    (κlim : M.IsLimitOrdinal κ) (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (cut : Je_cutpoint_d A κ γ j α) (above : M.mem κ α)
    (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ j)
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ γ A EC Full)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Full D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x v, Rd_entry_d x v Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t v ↔ M.mem t y ∧ M.mem t γ)
    (selected : Je_fragment_d α Full H) :
    ∃ G V F p k, Dj_real_d (ZF.modelsKP Z) κ A γ α B j A G V F ∧ Dj_principal_d κ α A G V F p ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p A V ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k V B ∧ It_comp_d p k j ∧
      (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
      (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) k) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
      Rd_entry_d κ α p ∧ (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ p) ∧
      Rd_entry_d α γ k ∧ (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ k) ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D ∧ Stacking_collapse_cert_2_2_d Z ω κ γ α A EC H ∧
      Dj_stock_d κ A G (fun f => M.mem f A) ∧ Dj_choice_d κ A G := by
  have oγ := cert.2.1.isCardinal.1
  have oα := oγ.mem cut.1
  have sub := oγ.transitive α cut.1
  have κγ := sub κ above
  have κA := map.inject.1.input_mem_of_pairMember map.move
  have inside := ja_value_trans_l (ZF.models_kpi_l Z) lev κ κA
  have joint := map.critical_cutpoint_directed_l Z hw oa lev κlim oγ κγ fixed cut
  obtain_dep ⟨G, Q, T, L, q, h, pool, qA, sq, choice, long, qMain, qMove, _, hInj, hDelta,
    hComp, hFixed, hγ⟩ := stacking_regular_realize_full_collapse_l Z map hw κlim oγ κγ oa lev fixed rows
  have close := je_cutpoint_fiber_closed_l Z long.toDj_ext_d.toDj_frame_d oγ cut
  obtain_dep ⟨V, F, e, short, eInj, eRead, _⟩ := long.short_factor_l Z sub ⟨κ, above⟩ joint
  obtain_dep ⟨d, dg, id⟩ := pool.identity_l Z inside
  have allSubsets (U : M.Domain) (_ : M.MemberSubset U Q) (uA : M.mem U A) : M.mem U A := uA
  have lo := short.coordinates_l Z pool sq qA allSubsets close dg id κlim.1 oα
  have hi := long.coordinates_l Z pool sq qA allSubsets (fun _ _ _ _ _ hit => hit) dg id κlim.1 oγ
  have eFixed ξ (ξα : M.mem ξ α) : Rd_entry_d ξ ξ e :=
    (eRead ξ ξ).mpr ⟨d, dg, ξ, ξα, lo ξ ξα, hi ξ (sub ξ ξα)⟩
  have constants x (xA : M.mem x A) : ∃ f, M.mem f G ∧ Rs_const_d κ x f := by
    obtain_dep ⟨v, _, xv⟩ := qMain.1.2.1 x xA
    obtain_dep ⟨_, f, fG, fx, _, _, _⟩ := (qMain.2 x v).mp xv
    exact ⟨f, fG, fx⟩
  obtain_dep ⟨p, pMain⟩ := short.principal_map_l Z constants
  obtain_dep ⟨u, _, κu⟩ := pMain.1.2.1 κ κA
  obtain_dep ⟨f, fG, fκ⟩ := constants κ κA
  have fu := short.const_at_l Z pMain above fG fκ κu
  have eq := short.constant_critical_value_l Z dg id fG fκ lo pool sq qA allSubsets close above fu
  have pMove : Rd_entry_d κ α p := eq ▸ κu
  have eMove := long.support_factor_principal_l Z sub eRead pMain qMain pMove qMove
  have pFixed ξ (ξκ : M.mem ξ κ) : Rd_entry_d ξ ξ p := by
    obtain_dep ⟨v, _, ξv⟩ := pMain.1.2.1 ξ (inside ξ ξκ)
    have trace := short.principal_subset_cut_l Z pMain choice pMove dg id lo
      (κlim.1.transitive ξ ξκ) ξv (fixed ξ ξκ)
    have same := Z.1.eq_of_same_members v ξ fun x =>
      (ra_cut_iff_l.mp trace x).trans ⟨And.left, fun xξ =>
        ⟨xξ, oα.transitive κ above x (κlim.1.transitive ξ ξκ x xξ)⟩⟩
    exact same ▸ ξv
  obtain_dep ⟨J, restrict, actual, certified⟩ :=
    stacking_regular_certified_principal_restriction_l Z short pMain choice pMove dg id lo
      (.inr cut.1) cert graph domain rows
  have same := Je_fragment_d.unique_l Z.1 actual selected
  have intrinsic : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D := same ▸ restrict
  have certH : Stacking_collapse_cert_2_2_d Z ω κ γ α A EC H := same ▸ certified
  obtainₛ k, kFn, chain := ⟪h ∘ e⟫ via eInj.1, hInj.1
  have kRead x z : Rd_entry_d x z k ↔ ∃ y, Rd_entry_d x y e ∧ Rd_entry_d y z h :=
    (chain x z).trans ⟨And.right, fun ⟨y, xy, yz⟩ =>
      ⟨eInj.1.input_mem_of_pairMember xy, y, xy, yz⟩⟩
  have kInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k V B := ⟨kFn, by
    intro x y z xz yz
    obtain ⟨a, xa, az⟩ := (kRead x z).mp xz
    obtain ⟨b, yb, bz⟩ := (kRead y z).mp yz
    exact eInj.2 x y b (hInj.2 a b z az bz ▸ xa) yb⟩
  have pInj := short.principal_inj_l Z pMain
  have commutes {x u z} (xu : Rd_entry_d x u p) (xz : Rd_entry_d x z j) : Rd_entry_d u z k := by
    obtain_dep ⟨v, xv, vz⟩ := (hComp.2 x z).mp xz
    exact (kRead u z).mpr ⟨v, long.support_factor_principal_l Z sub eRead pMain qMain xu xv, vz⟩
  have factor : It_comp_d p k j := by
    refine ⟨fun r hr => ?_, fun x z => ⟨?_, ?_⟩⟩
    · obtain ⟨x, _, y, _, tag⟩ := (fn0_of_function_l (ZF.modelsKP Z) map.inject.1).1 r hr
      exact ⟨x, y, tag⟩
    · intro xz
      obtain_dep ⟨u, _, xu⟩ := pMain.1.2.1 x (map.inject.1.input_mem_of_pairMember xz)
      exact ⟨u, xu, commutes xu xz⟩
    · rintro ⟨u, xu, uz⟩
      obtain_dep ⟨v, _, xv⟩ := map.inject.1.2.2 x (pInj.1.input_mem_of_pairMember xu)
      exact kFn.1.2 u v z (commutes xu xv) uz ▸ xv
  have kDelta {n : Nat} {φ : Formula 1 n} (dp : φ.IsDelta0) (cp : φ.FreeClosed)
      (ρ σ : Env M n) (par : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) k) :
      Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
    obtain_dep ⟨f, legs⟩ := Classical.axiomOfChoice fun i => (kRead _ _).mp (par i)
    let η : Env M n := ⟨f, ρ.free⟩
    exact (short.support_factor_delta_l Z long sub eInj eRead choice dp cp ρ η
      (fun i => (legs i).1)).trans (hDelta dp cp η σ (fun i => (legs i).2))
  exact ⟨G, V, F, p, k, short, pMain, pInj, kInj, factor,
    fun dp cp ρ σ par => short.principal_delta_l Z pMain choice dp cp ρ σ par, kDelta,
    pMove, pFixed, (kRead α γ).mpr ⟨γ, eMove, hγ⟩,
    fun ξ ξα => (kRead ξ ξ).mpr ⟨ξ, eFixed ξ ξα, hFixed ξ (sub ξ ξα)⟩, intrinsic, certH, pool, choice⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
