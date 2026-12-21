import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedHistory

/-!
# Measured named truth with a Δ₀ named compilation

The hypothesis `bounded` concerns `sharp_named_formula_m` itself. The conclusion
uses `lp_expanded_satisfies_l` over the entire `ja_model_l Z a`. Member-fullness
supplies this bridge for that syntactic fragment. The general expanded-formula
obligation still requires a layer-to-class elementarity or reflection argument.
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}}

/-- Include the actual elements of a named layer in its Jensen class. -/
def sharp_named_layer_class_map_l (Z : M.Models ZF) {a X : M.Domain}
    (layer : Ja_member_d a X) {nx : Nonempty {x // M.mem x X}}
    (x : (rt_model_l X nx).Domain) : (ja_model_l Z a).Domain :=
  ⟨x.val, layer.transitive_l Z x.property⟩

/-- A Δ₀ named compilation reads expanded truth on the full Jensen class. -/
theorem sharp_named_delta0_layer_class_l
    (Z : M.Models ZF) {a X : M.Domain} (layer : Ja_member_d a X)
    (tr : M.TransitiveSet X) {nx : Nonempty {x // M.mem x X}} (ha : M.mem a X)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (bounded : (sharp_named_formula_m p (.newest : Term (n + 1))
      (fun i => .bound i.succ)).IsDelta0)
    (ρ : Env (rt_model_l X nx) n) :
    lp_expanded_satisfies_l
      (fun x : (rt_model_l X nx).Domain => M.mem x.val a) ρ p ↔
    lp_expanded_satisfies_l
      (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
      (image_env_l (sharp_named_layer_class_map_l Z layer) ρ) p := by
  let S := rt_model_l X nx
  let L := ja_model_l Z a
  let f : S.Domain → L.Domain := sharp_named_layer_class_map_l Z layer
  let name : S.Domain := ⟨a, ha⟩
  let q := sharp_named_formula_m p (.newest : Term (n + 1)) (fun i => .bound i.succ)
  have inj : Function.Injective f := by
    intro x y same
    apply Subtype.ext
    simpa [f, sharp_named_layer_class_map_l] using congrArg Subtype.val same
  have full (x : S.Domain) (y : L.Domain) :
      L.mem y (f x) ↔ ∃ z : S.Domain, S.mem z x ∧ f z = y := by
    constructor
    · intro hy
      exact ⟨⟨y.val, tr x.val x.property y.val hy⟩, hy, Subtype.ext rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  have moved : Formula.satisfies (ρ.push name) q ↔
      Formula.satisfies (image_env_l f (ρ.push name)) q :=
    delta0_image_l f inj full bounded (ρ.push name)
  have left := sharp_named_formula_sat_l (rt_model_ext_l Z.1 tr nx) p closed name
    .newest (fun i => .bound i.succ) (ρ.push name) ρ rfl (fun _ => rfl)
  have right := sharp_named_formula_sat_l (ja_model_zf_l Z a).1 p closed (f name)
    .newest (fun i => .bound i.succ) (image_env_l f (ρ.push name))
    (image_env_l f ρ) rfl (fun _ => rfl)
  exact left.symm.trans (moved.trans right)

/-- The original bit reads full-class truth at every actual target tail tuple
when the named compilation has a Δ₀ certificate. -/
theorem Sharp_relative_measured_window_m.read_delta0_class_l
    {Z : M.Models ZF} {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source)
    {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}}
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (bounded : (sharp_named_formula_m p (.newest : Term (n + 1))
      (fun i => .bound i.succ)).IsDelta0) :
    ∃ len q l F r num bit, Num_d n len ∧
      Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      ∀ g : Fin n → (rt_model_l (window.image source.X) ny).Domain,
        (∀ i, M.mem (g i).val (window.image source.H)) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit source.D ↔ lp_expanded_satisfies_l
          (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
          (image_env_l (sharp_named_layer_class_map_l Z window.target_in_class_l)
            ⟨g, fun _ => ⟨a, window.name_mem⟩⟩) p) := by
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, _, targetRead⟩ :=
    window.read_expanded_l (nx := nx) (ny := ny) p closed
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, ?_⟩
  intro g inH ordered
  exact (targetRead g inH ordered).trans
    (sharp_named_delta0_layer_class_l Z window.target_in_class_l
      (ja_value_trans_l (ZF.models_kpi_l Z) window.layer) window.name_mem p closed bounded _)

/-- The actual κ row consumes the target readback for the Δ₀ named fragment. -/
theorem Sharp_relative_measured_window_m.critical_delta0_class_l
    {Z : M.Models ZF} {ω κ U a : M.Domain}
    {source : Sharp_relative_measured_source_m Z ω κ U a}
    (window : Sharp_relative_measured_window_m Z source)
    (p : LpExpandedFormula 1) (closed : p.FreeClosed)
    (bounded : (sharp_named_formula_m p (.newest : Term 2)
      (fun i => .bound i.succ)).IsDelta0) :
    ∃ len q l F r num bit, Num_d 1 len ∧
      Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      Rd_entry_d κ κ (window.image source.E) ∧
      (M.mem bit source.D ↔ lp_expanded_satisfies_l
        (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
        ⟨fun _ => ⟨κ, ja_member_ordinal_l Z a source.limit.1⟩,
          fun _ => ⟨a, sharp_relative_em_real_in_l Z source.omega source.real⟩⟩ p) := by
  let nx : Nonempty {x // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
  let ny : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read⟩ :=
    window.read_delta0_class_l (nx := nx) (ny := ny) p closed bounded
  let point : (rt_model_l (window.image source.X) ny).Domain :=
    ⟨κ, window.inside κ window.critical_in_window⟩
  let g : Fin 1 → (rt_model_l (window.image source.X) ny).Domain := fun _ => point
  have ordered (i j : Fin 1) (lt : i < j) : M.mem (g i).val (g j).val := by
    have same : i = j := Subsingleton.elim i j
    subst i
    exact (Nat.lt_irrefl j.val lt).elim
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat,
    window.critical_at_index_l, ?_⟩
  exact read g (fun _ => window.critical_in_window) ordered

end YesMetaZFC.SetTheory.InnerModel
