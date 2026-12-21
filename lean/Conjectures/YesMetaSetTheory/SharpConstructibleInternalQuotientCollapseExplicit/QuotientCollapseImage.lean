import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.QuotientImage
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 内部等价类商的实际 Mostowski 图 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (ZM : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include ZM ZN inj full

private theoremₛ quotient_wf_reflect_l {C S : M.Domain}
    (hw : Wf_rel_d (e C) (e S)) : Wf_rel_d C S := by
  intro Y sub nonempty
  obtain ⟨a, ha⟩ := nonempty
  have sub' : N.MemberSubset (e Y) (e C) := (image_subset_iff_l e inj full).mpr sub
  obtain_dep ⟨x, hx, minimal⟩ := hw (e Y) sub'
    ⟨e a, (image_member_l e inj full).mpr ha⟩
  obtain ⟨b, hb, rfl⟩ := (full Y x).mp hx
  exact ⟨b, hb, fun c hc cb => minimal (e c) ((image_member_l e inj full).mpr hc)
    ((image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP ZM)) ZN.1 c b S).mp cb)⟩

private theoremₛ quotient_iso_image_l {C S U f : M.Domain}
    (h : Wc_iso_d C S U f) : Wc_iso_d (e C) (e S) (e U) (e f) := by
  let ρ : Env M 4 := ⟨fun i => [C, S, U, f].get i, fun _ => C⟩
  exact (wc_iso_sat_l ZN.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l e inj full (wc_iso_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp
      ((wc_iso_sat_l ZM.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr h))

/-- Rebuild the canonical quotient and its collapse in the inner model. An
outer collapse provides well-foundedness and extensionality of the common
quotient relation. Uniqueness identifies all six actual set values. -/
theoremₛ quotient_collapse_preimage_l {A E R : M.Domain} {q C S U f g : N.Domain}
    (quot : Qt_map_d (e A) (e E) q C) (relation : Qt_relation_d (e R) q S)
    (iso : Wc_iso_d C S U f) (fn : Fn0_d (e A) U g)
    (graph : ∀ a x, Rd_entry_d a x g ↔ ∃ c, Rd_entry_d a c q ∧ Rd_entry_d c x f) :
    ∃ q₀ C₀ S₀ U₀ f₀ g₀ : M.Domain,
      Qt_map_d A E q₀ C₀ ∧ Qt_relation_d R q₀ S₀ ∧ Wc_iso_d C₀ S₀ U₀ f₀ ∧
      Fn0_d A U₀ g₀ ∧
      (∀ a x, Rd_entry_d a x g₀ ↔ ∃ c, Rd_entry_d a c q₀ ∧ Rd_entry_d c x f₀) ∧
      e q₀ = q ∧ e C₀ = C ∧ e S₀ = S ∧ e U₀ = U ∧ e f₀ = f ∧ e g₀ = g := by
  obtain_dep ⟨q₀, C₀, quot₀⟩ := qt_map_exists_l ZM A E
  obtain ⟨eqQ, eqC⟩ := Qt_map_d.unique_l ZN.1
    (Qt_map_d.image_l (ZF.modelsKP ZM) (ZF.modelsKP ZN) e inj full quot₀) quot
  subst q
  subst C
  obtain_dep ⟨S₀, relation₀⟩ := qt_relation_exists_l ZM (R := R) quot₀.function
  have eqS := Qt_relation_d.unique_l (ZF.modelsKP ZN)
    (Qt_relation_d.image_l (ZF.modelsKP ZM) (ZF.modelsKP ZN) e inj full quot₀.function relation₀) relation
  subst S
  have entry := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP ZM)) ZN.1
  have wf₀ : Wf_rel_d C₀ S₀ :=
    quotient_wf_reflect_l ZM ZN e inj full (iso.well_founded_l (ZF.modelsKP ZN))
  have ext := Wc_iso_d.extensional_l ZN.1 iso
  have ext₀ : Wc_ext_d C₀ S₀ := by
    intro a ha b hb same
    apply inj
    apply ext (e a) ((image_member_l e inj full).mpr ha)
      (e b) ((image_member_l e inj full).mpr hb)
    intro z hz
    obtain ⟨c, hc, rfl⟩ := (full C₀ z).mp hz
    exact (entry c a S₀).symm.trans ((same c hc).trans (entry c b S₀))
  obtain_dep ⟨U₀, f₀, iso₀⟩ := wc_iso_exists_l (ZF.modelsKP ZM) (ZF.separates_l ZM) wf₀ ext₀
  have iso' := quotient_iso_image_l ZM ZN e inj full iso₀
  have eqU := iso'.unique_l ZN iso
  have eqF := iso'.graph_unique_l ZN iso
  subst U
  subst f
  obtainₛ g₀, gFn₀, read := ⟪f₀ ∘ q₀⟫ via
    (fn0_function_l (ZF.modelsKP ZM) quot₀.function), (fn0_function_l (ZF.modelsKP ZM) iso₀.function)
  have graph₀ a x : Rd_entry_d a x g₀ ↔ ∃ c, Rd_entry_d a c q₀ ∧ Rd_entry_d c x f₀ :=
    (read a x).trans ⟨fun ⟨_, c, ac, cx⟩ => ⟨c, ac, cx⟩,
      fun ⟨c, ac, cx⟩ => ⟨(quot₀.function.bound_l ac).1, c, ac, cx⟩⟩
  have gFn' : Fn0_d (e A) (e U₀) (e g₀) :=
    fn0_of_function_l (ZF.modelsKP ZN) (image_function_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN))
      e inj full gFn₀)
  have eqG : e g₀ = g := gFn'.ext_l ZN.1 fn (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := (full A a).mp ha
    obtain_dep ⟨c, hc, bc⟩ := quot₀.function.2.1 b hb
    obtain_dep ⟨x, _, cx⟩ := iso₀.function.2.1 c hc
    exact ⟨e x, (entry b x g₀).mp ((graph₀ b x).mpr ⟨c, bc, cx⟩),
      (graph (e b) (e x)).mpr ⟨e c, (entry b c q₀).mp bc, (entry c x f₀).mp cx⟩⟩)
  exact ⟨q₀, C₀, S₀, U₀, f₀, g₀, quot₀, relation₀, iso₀, fn0_of_function_l (ZF.modelsKP ZM) gFn₀,
    graph₀, rfl, rfl, rfl, rfl, rfl, eqG⟩

end YesMetaZFC.SetTheory.Internal
