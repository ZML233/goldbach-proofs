import YesMetaZFC.Model.SetTheory.LevyReflection
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedDelta0ClassTruth

/-! # Finite named reflection on the original relative Jensen class -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The finite reflection list uses the unrelativized named compilation. -/
noncomputable def sharp_named_reflection_query_l {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed) : Lr_formula :=
  ⟨n + 1, sharp_named_formula_m p .newest (fun i => .bound i.succ),
    sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl)⟩

/-- A rank layer computed in the full class with the actual name as an element. -/
structure Sharp_named_reflection_window_m (a : M.Domain) (queries : List Lr_formula) where
  index : (ja_model_l Z a).Domain
  carrier : (ja_model_l Z a).Domain
  rank : V_d (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z a))) index carrier
  limit : (ja_model_l Z a).IsLimitOrdinal index
  name_mem : M.mem a carrier.val
  reflect : ∀ q ∈ queries, Lr_reflect_d (M := ja_model_l Z a) q.2.val carrier

namespace Sharp_named_reflection_window_m

variable {Z} {a : M.Domain} {queries : List Lr_formula}
  (reflection : Sharp_named_reflection_window_m Z a queries)

theorem transitive_l : M.TransitiveSet reflection.carrier.val := by
  have tr := v_transitive_l (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z a))) reflection.rank
  intro x hx y hy
  let X : (ja_model_l Z a).Domain := ⟨x, reflection.carrier.property.transitive_l Z hx⟩
  let Y : (ja_model_l Z a).Domain := ⟨y, X.property.transitive_l Z hy⟩
  exact tr X hx Y hy

/-- The inclusion preserves the name and every coordinate of the environment. -/
theorem read_l {nx : Nonempty {x // M.mem x reflection.carrier.val}}
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (query : sharp_named_reflection_query_l p closed ∈ queries)
    (ρ : Env (rt_model_l reflection.carrier.val nx) n) :
    lp_expanded_satisfies_l
      (fun x : (rt_model_l reflection.carrier.val nx).Domain => M.mem x.val a) ρ p ↔
    lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
      (image_env_l (sharp_named_layer_class_map_l Z reflection.carrier.property) ρ) p := by
  let N := rt_model_l reflection.carrier.val nx
  let L := ja_model_l Z a
  let f : N.Domain → L.Domain := sharp_named_layer_class_map_l Z reflection.carrier.property
  let name : N.Domain := ⟨a, reflection.name_mem⟩
  let φ : Formula 1 (n + 1) := sharp_named_formula_m p .newest (fun i => .bound i.succ)
  have cφ : φ.FreeClosed := sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl)
  let σ := ρ.push name
  let η := image_env_l f σ
  let ψ : Formula 1 (n + 2) := lr_rel_m φ .newest (fun i => .bound i.succ)
  have inside (i : Fin (n + 1)) : L.mem (η.bound i) reflection.carrier := (σ.bound i).property
  have reflect : Formula.satisfies η φ ↔ Formula.satisfies (η.push reflection.carrier) ψ :=
    reflection.reflect (sharp_named_reflection_query_l p closed) query η inside
  have outward : Formula.satisfies (η.push reflection.carrier) ψ ↔
      Formula.satisfies (image_env_l (M := L) (N := M) Subtype.val (η.push reflection.carrier)) ψ :=
    delta0_image_l (M := L) (N := M) Subtype.val (fun _ _ same => Subtype.ext same)
      (ja_full_l Z a) (lr_rel_delta_l φ _ _) (η.push reflection.carrier)
  have relative := sc_relative_sat_l reflection.transitive_l nx φ cφ σ
    (image_env_l (M := L) (N := M) Subtype.val (η.push reflection.carrier))
    (.newest : Term (n + 2)) (fun i => .bound i.succ) rfl (fun _ => rfl)
  have localRead := sharp_named_formula_sat_l (rt_model_ext_l Z.1 reflection.transitive_l nx)
    p closed name .newest (fun i => .bound i.succ) σ ρ rfl (fun _ => rfl)
  have classRead := sharp_named_formula_sat_l (ja_model_zf_l Z a).1 p closed (f name)
    .newest (fun i => .bound i.succ) η (image_env_l f ρ) rfl (fun _ => rfl)
  exact localRead.symm.trans
    (relative.symm.trans (outward.symm.trans (reflect.symm.trans classRead)))

/-- An environment in a contained layer takes the same actual values in the reflector. -/
def layer_map_l {X : M.Domain} (included : M.mem X reflection.carrier.val)
    {nx : Nonempty {x // M.mem x X}} {ny : Nonempty {x // M.mem x reflection.carrier.val}}
    (x : (rt_model_l X nx).Domain) : (rt_model_l reflection.carrier.val ny).Domain :=
  ⟨x.val, reflection.transitive_l X included x.val x.property⟩

end Sharp_named_reflection_window_m

/-- A given layer and its name lie in one actual reflector for all queries in the list. -/
theorem sharp_named_finite_reflection_l {a X : M.Domain}
    (layer : Ja_member_d a X) (name_mem : M.mem a X) (queries : List Lr_formula) :
    ∃ reflection : Sharp_named_reflection_window_m Z a queries, M.mem X reflection.carrier.val := by
  let W := ja_model_zf_l Z a
  let I := kp_pair_l (ZF.modelsKP W)
  let X₀ : (ja_model_l Z a).Domain := ⟨X, layer⟩
  obtain ⟨index, carrier, rank, limit, contains, reflect⟩ := ZF.lr_finite_l I W queries X₀
  let a₀ : (ja_model_l Z a).Domain := ⟨a, layer.transitive_l Z name_mem⟩
  have named : M.mem a carrier.val := v_transitive_l I rank X₀ contains a₀ name_mem
  exact ⟨⟨index, carrier, rank, limit, named, reflect⟩, contains⟩

namespace Sharp_relative_measured_window_m

variable {Z} {ω κ U a : M.Domain} {source : Sharp_relative_measured_source_m Z ω κ U a}
  (window : Sharp_relative_measured_window_m Z source)

/-- The original target window lies in a simultaneous finite reflector. -/
theorem finite_named_reflection_l (queries : List Lr_formula) :
    ∃ reflection : Sharp_named_reflection_window_m Z a queries,
      M.mem (window.image source.X) reflection.carrier.val :=
  sharp_named_finite_reflection_l Z window.target_in_class_l window.name_mem queries

/-- Every tuple in the measured window has the same coordinates in the reflector and the class. -/
theorem reflection_truth_l {queries : List Lr_formula}
    (reflection : Sharp_named_reflection_window_m Z a queries)
    (included : M.mem (window.image source.X) reflection.carrier.val)
    {nx : Nonempty {x // M.mem x (window.image source.X)}}
    {ny : Nonempty {x // M.mem x reflection.carrier.val}}
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (query : sharp_named_reflection_query_l p closed ∈ queries)
    (ρ : Env (rt_model_l (window.image source.X) nx) n) :
    lp_expanded_satisfies_l (fun x : (rt_model_l reflection.carrier.val ny).Domain => M.mem x.val a)
      (image_env_l (reflection.layer_map_l included) ρ) p ↔
    lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
      (image_env_l (sharp_named_layer_class_map_l Z window.target_in_class_l) ρ) p := by
  have coordinates :
      image_env_l (sharp_named_layer_class_map_l Z reflection.carrier.property)
        (image_env_l (reflection.layer_map_l included (ny := ny)) ρ) =
      image_env_l (sharp_named_layer_class_map_l Z window.target_in_class_l) ρ := by
    rfl
  rw [← coordinates]
  exact reflection.read_l p closed query (image_env_l (reflection.layer_map_l included) ρ)

/-- The original bit for a Δ₀ named compilation reads the same actual tail in this reflector. -/
theorem read_delta0_reflection_l {queries : List Lr_formula}
    (reflection : Sharp_named_reflection_window_m Z a queries)
    (included : M.mem (window.image source.X) reflection.carrier.val)
    {nx : Nonempty {x // M.mem x (window.image source.X)}}
    {ny : Nonempty {x // M.mem x reflection.carrier.val}}
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (query : sharp_named_reflection_query_l p closed ∈ queries)
    (bounded : (sharp_named_formula_m p (.newest : Term (n + 1))
      (fun i => .bound i.succ)).IsDelta0) :
    ∃ len q l F r num bit, Num_d n len ∧
      Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      ∀ g : Fin n → (rt_model_l (window.image source.X) nx).Domain,
        (∀ i, M.mem (g i).val (window.image source.H)) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit source.D ↔ lp_expanded_satisfies_l
          (fun x : (rt_model_l reflection.carrier.val ny).Domain => M.mem x.val a)
          (image_env_l (reflection.layer_map_l included) ⟨g, fun _ => ⟨a, window.name_mem⟩⟩) p) := by
  let ns : Nonempty {x // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read⟩ :=
    window.read_delta0_class_l (nx := ns) (ny := nx) p closed bounded
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, ?_⟩
  intro g inH ordered
  exact (read g inH ordered).trans
    (window.reflection_truth_l reflection included (nx := nx) (ny := ny) p closed query
      ⟨g, fun _ => ⟨a, window.name_mem⟩⟩).symm

/-- The actual κ row reads the original bounded bit in a reflector for the entire list. -/
theorem critical_delta0_reflection_l (queries : List Lr_formula)
    (p : LpExpandedFormula 1) (closed : p.FreeClosed)
    (bounded : (sharp_named_formula_m p (.newest : Term 2)
      (fun i => .bound i.succ)).IsDelta0) :
    ∃ (reflection : Sharp_named_reflection_window_m Z a
        (sharp_named_reflection_query_l p closed :: queries))
      (included : M.mem (window.image source.X) reflection.carrier.val)
      (len q l F r num bit : M.Domain), Num_d 1 len ∧
      Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      Rd_entry_d κ κ (window.image source.E) ∧
      let nx : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
      let ny : Nonempty {x // M.mem x reflection.carrier.val} := ⟨⟨a, reflection.name_mem⟩⟩
      let critical : (rt_model_l (window.image source.X) nx).Domain :=
        ⟨κ, window.inside κ window.critical_in_window⟩
      let ρ : Env (rt_model_l (window.image source.X) nx) 1 :=
        ⟨fun _ => critical, fun _ => ⟨a, window.name_mem⟩⟩
      (M.mem bit source.D ↔ lp_expanded_satisfies_l
        (fun x : (rt_model_l reflection.carrier.val ny).Domain => M.mem x.val a)
        (image_env_l (reflection.layer_map_l included) ρ) p) := by
  obtain ⟨reflection, included⟩ :=
    window.finite_named_reflection_l (sharp_named_reflection_query_l p closed :: queries)
  let nx : Nonempty {x // M.mem x (window.image source.X)} := ⟨⟨a, window.name_mem⟩⟩
  let ny : Nonempty {x // M.mem x reflection.carrier.val} := ⟨⟨a, reflection.name_mem⟩⟩
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read⟩ :=
    window.read_delta0_reflection_l reflection included (nx := nx) (ny := ny)
      p closed (List.mem_cons_self ..) bounded
  let critical : (rt_model_l (window.image source.X) nx).Domain :=
    ⟨κ, window.inside κ window.critical_in_window⟩
  let g : Fin 1 → (rt_model_l (window.image source.X) nx).Domain := fun _ => critical
  have ordered (i j : Fin 1) (lt : i < j) : M.mem (g i).val (g j).val := by
    have same : i = j := Subsingleton.elim i j
    subst i
    exact (Nat.lt_irrefl j.val lt).elim
  exact ⟨reflection, included, len, q, l, F, r, num, bit, arity, form, number, pair, nat,
    window.critical_at_index_l, read g (fun _ => window.critical_in_window) ordered⟩

end Sharp_relative_measured_window_m
end YesMetaZFC.SetTheory.InnerModel
