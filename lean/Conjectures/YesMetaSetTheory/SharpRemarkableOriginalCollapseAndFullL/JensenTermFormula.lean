import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaCollapse
import YesMetaZFC.Model.SetTheory.EM.StandardTerm

/-! # Parameter-free EM term evaluation in an actual transitive collapse -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
variable {ω α : M.Domain}

/-- Bind the default empty set before evaluating the original term. -/
private noncomputable def empty_generator_term_m {T : M.Domain} {n : Nat}
    (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T)) : Formula 0 (n + 1) :=
  .existsE (.conj (source_core_l (Formula.isEmpty .newest))
    (st_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t (fun i => (.bound i.castSucc : Term (n + 1)).weaken)
      .newest (.bound (Fin.last n) : Term (n + 1)).weaken))

private theoremₛ empty_generator_term_closed_l {T : M.Domain} {n : Nat}
    (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T)) :
    (empty_generator_term_m (ZC := ZC) t).FreeClosed :=
  ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl),
    st_term_closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t _ _ _ (fun _ => rfl) rfl rfl⟩

private theoremₛ empty_generator_term_source_l {c X R B C S T D G : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D G) (empty : ∀ z, ¬ M.mem z B)
    {n : Nat} (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T))
    (e : FreeVarId → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1).Domain)
    (v : Fin n → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1).Domain)
    (x : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1).Domain) :
    St_pred_d (empty_generator_term_m (ZC := ZC) t) e v x ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G (fun i => (v i).val) (St_realize_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t) x.val := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1
  let ρ : Env N (n + 1) := St_env_m e v x
  let b : N.Domain := ⟨B, weak.point⟩
  have ext := smem_ext_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src.1 src.2 tr (ZFC.models_zf_l ZC).1
  have noMember (y : N.Domain) : ¬ N.mem y b :=
    fun h => empty y.val ((smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src.1 src.2 y b).mp h)
  have default (z : N.Domain) :
      (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push z) (source_core_l (Formula.isEmpty .newest)) ↔ z = b := by
    refine (source_core_sat_l _ (ρ.push z)).trans
      ((Formula.satisfies_isEmpty_iff (ρ.push z) .newest).trans ?_)
    change (∀ y, ¬ N.mem y z) ↔ z = b
    exact ⟨fun hz => ext.eq_of_same_members z b (fun y => iff_of_false (hz y) (noMember y)),
      fun hz => hz.symm ▸ noMember⟩
  have value : (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push b) (st_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t
        (fun i => (.bound i.castSucc : Term (n + 1)).weaken)
        .newest (.bound (Fin.last n) : Term (n + 1)).weaken) ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G (fun i => (v i).val) (St_realize_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t) x.val := by
    simpa only [Definitional.Term.eval_weaken, Term.eval_bound, ρ, St_env_m,
      Fin.lastCases_castSucc, Fin.lastCases_last] using
      (st_term_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw src.1 b weak ext t (ρ.push b)
        (fun i => (.bound i.castSucc : Term (n + 1)).weaken)
        .newest (.bound (Fin.last n) : Term (n + 1)).weaken rfl)
  change (∃ z : N.Domain, (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push z) (source_core_l (Formula.isEmpty .newest)) ∧
    (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push z) (st_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t (fun i => (.bound i.castSucc : Term (n + 1)).weaken)
      .newest (.bound (Fin.last n) : Term (n + 1)).weaken)) ↔ _
  constructor
  · rintro ⟨z, hz, eval⟩
    exact value.mp ((default z).mp hz ▸ eval)
  · intro eval
    exact ⟨b, (default b).mpr rfl, value.mpr eval⟩

section Source
variable {B T c X R C S D G H θ E κ J Δ Cf Q Sf P Tf Af Ff U : M.Domain}
  (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D G) (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
  (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ord : M.IsOrdinal κ)
  (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
  (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q Sf P Tf J Af Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (cover : M.MemberSubset ω θ)
  (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
variable (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1))
  (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ))
  {nu : Nonempty ((fun a : M.Domain => {x : M.Domain // M.mem x a}) U)} (collapse : qM.model.Domain → (rt_model_l U nu).Domain)
  (onto : Function.Surjective collapse)
  (member : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (collapse x) (collapse y))

include src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness onto member in
/-- The original ordinal term has a unique value formula in the same transitive collapse.
    The default empty set is bound in the formula. -/
theoremₛ sharp_em_pure_term_unique_formula_l
    (empty : ∀ x, ¬ M.mem x B) (trU : M.TransitiveSet U)
    {n : Nat} (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T)) :
    ∃ φ : Formula 0 (n + 1), φ.FreeClosed ∧
      St_unique_d φ (fun _ => (fun {n : Nat} (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T)) => collapse (qM.term (t.subst (fun i => .gen (.inr (names i)))))) names t) (fun i => (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => collapse (qM.term (.gen (.inr i)))) (names i))
        ((fun {n : Nat} (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T)) => collapse (qM.term (t.subst (fun i => .gen (.inr (names i)))))) names t) := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1
  let namesIn (i : Fin n) : (fun a : M.Domain => {x : M.Domain // M.mem x a}) B ⊕ (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := .inr (names i)
  let s : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) := t.subst (fun i => .gen (namesIn i))
  let ts : Fin (n + 1) → (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) := Fin.lastCases s (fun i => .gen (namesIn i))
  let F := bl_finite_source_l (ZFC.models_zf_l ZC) src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness s
  obtain ⟨p, hp⟩ := F.place (List.ofFn ts)
  let σ : Env N (n + 1) := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let a (i : Fin n) := p (names i)
  let args (i : Fin n) : Term (n + 1) := .bound i.castSucc
  let out : Term (n + 1) := .bound (Fin.last n)
  let φ := empty_generator_term_m (ZC := ZC) t
  let ψ := st_unique_m φ args out
  have closed := empty_generator_term_closed_l (ZC := ZC) t
  have uniqueClosed : ψ.FreeClosed := st_unique_closed_l φ closed args (fun _ => rfl) out rfl
  have sourceArgs : (fun i => (args i).eval σ) = a := by
    funext i
    have slot : ts i.castSucc = .gen (.inr (names i)) :=
      Fin.lastCases_castSucc (motive := fun _ => (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T)) (last := s)
        (cast := fun j => .gen (namesIn j)) i
    exact (congrArg (F.value p) slot).trans
      (bl_value_gen_l (ZFC.models_zf_l ZC) src weak BX hw p (names i))
  have sourceOut : out.eval σ = F.value p s :=
    congrArg (F.value p) (Fin.lastCases_last (motive := fun _ => (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T)) (last := s)
      (cast := fun i => .gen (namesIn i)))
  have value : Wt_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G (fun i => (a i).val) (St_realize_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t) (F.value p s).val :=
    (st_eval_rename_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 weak.graph.1 namesIn
      (Subtype.val ∘ bl_seed_value_l (ZFC.models_zf_l ZC) src BX p) t _).mp
        (bl_value_spec_l (ZFC.models_zf_l ZC) src weak BX hw p s)
  have read (y : N.Domain) := empty_generator_term_source_l (ZC := ZC) hw
    src tr weak empty t σ.free a y
  have inSource : (Definitional.Semantics.satisfies Semantics.interpretation) σ ψ := by
    apply (st_unique_sat_l (smem_ext_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src.1 src.2 tr (ZFC.models_zf_l ZC).1) σ φ args out).mpr
    rw [sourceArgs, sourceOut]
    exact ⟨(read _).mpr value, fun y hy => Subtype.ext
      (wt_eval_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 weak.graph.1 _ _ ((read y).mp hy) value)⟩
  let η : Env qM.model (n + 1) :=
    ⟨qM.term ∘ ts, fun _ => qM.term F.base⟩
  have inQuotient : (Definitional.Semantics.satisfies Semantics.interpretation) η ψ := (qM.truth_l F ψ uniqueClosed ts hp).mpr inSource
  have inStage := (pure_raise_sat_l ψ (image_env_l collapse η)).mp
    ((formula_image_l collapse onto member (pure_raise_m ψ) η).mp
      ((pure_raise_sat_l ψ η).mpr inQuotient))
  let x := (fun {n : Nat} (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T)) => collapse (qM.term (t.subst (fun i => .gen (.inr (names i)))))) names t
  let τ : Env (rt_model_l U nu) (n + 1) := St_env_m (fun _ => x) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => collapse (qM.term (.gen (.inr i)))) ∘ names) x
  have same : (image_env_l collapse η).bound = τ.bound := by
    funext i
    change collapse (qM.term (ts i)) = Fin.lastCases x ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => collapse (qM.term (.gen (.inr i)))) ∘ names) i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [ts, Fin.lastCases_last] <;> rfl
    · simp only [ts, Fin.lastCases_castSucc] <;> rfl
  refine ⟨φ, closed, ?_⟩
  have ext := rt_model_ext_l (ZFC.models_zf_l ZC).1 trU nu
  have unique := (st_unique_sat_l ext τ φ args out).mp
    ((pure_closed_env_l ψ uniqueClosed same).mp inStage)
  simpa only [args, out, τ, St_env_m, Term.eval_bound, Fin.lastCases_castSucc, Fin.lastCases_last,
    Function.comp_apply] using unique

end Source
end YesMetaZFC.SetTheory.InnerModel
