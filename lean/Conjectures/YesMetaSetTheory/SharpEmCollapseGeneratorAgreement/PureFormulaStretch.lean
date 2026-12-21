import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSourceStretch
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaDiagram

/-! # The pure formula real in a generated model of any ordinal length -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω B α T Δ real : M.Domain}

/-- Every instance reads the real on the corresponding generators of a single
quotient. The free assignment is arbitrary because the formulas are closed. -/
noncomputable def Sharp_em_diagram_d (qM : (Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))) : Prop :=
  ∀ {m : Nat} (queries : Fin m → Sharp_formula_instance_m (M := M) α) (q : Fin m)
    (z : qM.model.Domain),
    Sharp_formula_truth_d Z ω real (queries q).formula ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => qM.term (.gen (.inr ((queries q).names i))), fun _ => z⟩ :
        Env qM.model (queries q).arity) (queries q).formula

section Source
variable {c X R C S D K H θ E κ J Cf Q S₀ P Tf A Ff : M.Domain}
  (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
  (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
  (ord : M.IsOrdinal κ) (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
  (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
  (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
  (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)

include tr weak BX HX hw oa ord κX cap ind family bp cover en inc in
/-- The finite diagram provides one placement for all queried generators and
the term truth lemma reads every signed instance at that placement. -/
theoremₛ Sharp_pure_real_d.stretch_diagram_l
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H real)
    (witness : Bl_witness_d ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))) (base : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) (qM : (Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))) :
    Sharp_em_diagram_d Z (real := real) qM := by
  intro m queries q z
  let hn : Nonempty {x // M.mem x X} := ⟨⟨B, weak.point⟩⟩
  let names := ([] : List {x // M.mem x α}) ++
    (List.ofFn fun j : Fin m => List.ofFn (queries j).names).flatten
  have ordH a (ha : M.mem a H) : M.IsOrdinal a := ord.mem (cap a ha)
  obtain_dep ⟨p, inside, grows, reads⟩ := code.finite_diagram_l (hn := hn)
    Z hw src tr HX weak.point BX ind cover en inc ordH oa queries []
  let F := bl_finite_source_l Z src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness base
  let ts (i : Fin (queries q).arity) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := .gen (.inr ((queries q).names i))
  have supports (a : {x // M.mem x α}) (ha : a ∈ bl_support_l Z (List.ofFn ts)) : a ∈ names := by
    obtain_dep ⟨t, ht, inTerm⟩ := (bl_support_iff_l Z).mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    have eq : a = (queries q).names i := by
      simpa only [ts, Wt_term_m.ord_support, List.mem_singleton] using inTerm
    subst a
    exact List.mem_append_right _ (List.mem_flatten.mpr
      ⟨List.ofFn (queries q).names, List.mem_ofFn.mpr ⟨q,rfl⟩, List.mem_ofFn.mpr ⟨i,rfl⟩⟩)
  have placed : Bl_finite_place_d Z Subtype.val H (List.ofFn ts) p :=
    ⟨fun a ha => (inside a (supports a ha)).1,
      fun a b ha hb ab => grows a b (supports a ha) (supports b hb) ab⟩
  have valid : F.valid (List.ofFn ts) p := placed
  let φ := (queries q).formula
  have closed := (queries q).closed
  let ρ : Env (rt_model_l X hn) (queries q).arity :=
    ⟨fun i => p ((queries q).names i), fun _ => ⟨B, weak.point⟩⟩
  let η : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) (queries q).arity := ⟨ρ.bound, ρ.free⟩
  let σ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) (queries q).arity := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let τ : Env qM.model (queries q).arity := ⟨qM.term ∘ ts, fun _ => qM.term F.base⟩
  have transfer : (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) η φ :=
    (pure_raise_sat_l φ ρ).symm.trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src hn (pure_raise_m φ) ρ).trans (pure_raise_sat_l φ η))
  have values : η.bound = σ.bound :=
    funext fun i => (bl_value_gen_l Z src weak BX hw p ((queries q).names i)).symm
  have truth : (Definitional.Semantics.satisfies Semantics.interpretation) τ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) σ φ := qM.truth_l F φ closed ts valid
  have free : (Definitional.Semantics.satisfies Semantics.interpretation) τ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation)
      (⟨qM.term ∘ ts, fun _ => z⟩ : Env qM.model (queries q).arity) φ :=
    pure_closed_env_l φ closed rfl
  exact (reads q).trans (transfer.trans
    ((pure_closed_env_l φ closed values).trans (truth.symm.trans free)))

include tr weak BX HX hw oa ord κX cap ind family bp cover en inc in
/-- The literal term quotient exists over each infinite ordinal in the
background. A quotient representative is a finite term in its names. -/
theoremₛ Sharp_pure_real_d.stretch_l
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H real)
    (witness : Bl_witness_d ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))) (infinite : M.MemberSubset ω α) :
    ∃ qM : (Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ)), Extensional qM.model ∧ Sharp_em_diagram_d Z (real := real) qM := by
  obtain_dep ⟨zero, hz⟩ := num_exists_l (ZF.modelsKP Z) 0
  let base : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := .gen (.inr ⟨zero, infinite _ (num_mem_l Z.1 hw hz)⟩)
  let F := bl_finite_source_l Z src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness base
  have types : Bl_types_d Z ω B α T (fun j => M.mem j Δ) := F.blueprint_types_l Z
  obtain ⟨qM⟩ := types.model_l Z ⟨base⟩
  exact ⟨qM, qM.extensional_l F (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 tr Z.1),
    code.stretch_diagram_l Z src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness base qM⟩

end Source
end YesMetaZFC.SetTheory.InnerModel
