import YesMetaZFC.SetTheory.Axioms.Constructible
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula

/-! # Recognizing the transitive models of the native constructibility sentence -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- The bounded certificate in the native sentence exhibits a whole macrolevel
    inside the transitive carrier for every element of that carrier. -/
private theoremₛ rt_vl_macro_cover_l {U : M.Domain}
    (nu : Nonempty {x // M.mem x U}) (tr : M.TransitiveSet U)
    (vl : (rt_model_l U nu).SatisfiesSentence Axioms.vl_axiom)
    (x : M.Domain) (xU : M.mem x U) :
    ∃ a Y, M.mem a U ∧ M.mem Y U ∧ J_d a Y ∧ M.mem x Y := by
  let N := rt_model_l U nu
  let point : N.Domain := ⟨x, xU⟩
  let ρ : Env N 0 := ⟨Fin.elim0, fun _ => point⟩
  let η := ρ.push point
  have native : Formula.satisfies ρ (.forallE (l_m .newest)) :=
    (Structure.satisfiesSentence_iff N Axioms.vl_axiom).mp vl ρ.free
  have existsWitness : Formula.satisfies η (.existsE (l0_m .newest (.bound 1))) :=
    (Formula.satisfies_forall_iff ρ (l_m .newest)).mp native point
  obtain ⟨T, hT⟩ := (Formula.satisfies_exists_iff η (l0_m .newest (.bound 1))).mp existsWitness
  let τ := image_env_l (N := M) Subtype.val (η.push T)
  have bounded : Formula.satisfies τ (l0_m .newest (.bound 1)) :=
    (rt_model_delta_l tr nu (l0_delta_l .newest (.bound 1)) (η.push T)).mp hT
  have cert : L0_d T.val x := (l0_sat_l (ZF.modelsKP Z) τ .newest (.bound 1)).mp bounded
  obtain_dep ⟨a, Y, aT, YT, oa, xY, A, F, history, aA, aY⟩ := cert
  have level : Jh_value_d a Y :=
    (rc_value_sat_l Z.1 jh_op_s (jh_env_l a) a Y).mpr ⟨T.val, A, F, history, aA, aY⟩
  exact ⟨a, Y, tr T.val T.property a aT, tr T.val T.property Y YT, ⟨oa, level⟩, xY⟩

include Z in
/-- The indices of macrolevels belonging to the carrier form a nonempty limit
    ordinal. Their union is the carrier by the bounded constructibility witnesses. -/
theoremₛ rt_jensen_of_vl_l {U : M.Domain}
    (nu : Nonempty {x // M.mem x U}) (tr : M.TransitiveSet U)
    (vl : (rt_model_l U nu).SatisfiesSentence Axioms.vl_axiom) :
    ∃ a, J_d a U := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨κ, oκ, ordinals⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tr
  let ψ : UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1) (jh_value_m (.bound 1) .newest) }
  let ρ : Env M 1 := ⟨fun _ => U, fun _ => U⟩
  have denote (i : M.Domain) : ψ.denote ρ i ↔ ∃ Y, M.mem Y U ∧ Jh_value_d i Y := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, jh_value_sat_l] <;> rfl
  obtain_dep ⟨a, ha⟩ := ZF.separation_exists_d Z ψ ρ κ
  have read i : M.mem i a ↔ M.mem i κ ∧ ∃ Y, M.mem Y U ∧ Jh_value_d i Y :=
    (ha i).trans (and_congr Iff.rfl (denote i))
  have trans : M.TransitiveSet a := by
    intro i ia k ki
    obtain_dep ⟨iκ, Y, YU, hY⟩ := (read i).mp ia
    obtain ⟨W, hW⟩ := jh_value_exists_l K k
    exact (read k).mpr ⟨oκ.transitive i iκ k ki, W, tr Y YU W (jh_value_mem_l K ki hW hY), hW⟩
  have oa := KP.ordinal_of_transitive_l (ZF.modelsKP Z) trans (fun i ia => oκ.mem ((read i).mp ia).1)
  have cover (x : M.Domain) (xU : M.mem x U) :
      ∃ i, M.mem i a ∧ ∃ Y, M.mem Y U ∧ Jh_value_d i Y ∧ M.mem x Y := by
    obtain_dep ⟨i, Y, iU, YU, hY, xY⟩ := rt_vl_macro_cover_l Z nu tr vl x xU
    exact ⟨i, (read i).mpr ⟨(ordinals i).mpr ⟨iU, hY.1⟩, Y, YU, hY.2⟩, Y, YU, hY.2, xY⟩
  obtain ⟨x⟩ := nu
  have nonempty : ∃ i, M.mem i a := (cover x.val x.property).imp fun _ h => h.1
  have later (i : M.Domain) (ia : M.mem i a) : ∃ k, M.mem k a ∧ M.mem i k := by
    obtain_dep ⟨_, Y, YU, hY⟩ := (read i).mp ia
    obtain_dep ⟨k, ka, W, _, hW, YW⟩ := cover Y YU
    refine ⟨k, ka, ?_⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oa.mem ia) (oa.mem ka) with rfl | ik | ki
    · have eq := jh_value_unique_l K hY hW
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) W (eq ▸ YW)).elim
    · exact ik
    · have WY := jh_value_mem_l K ki hW hY
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) Y (jh_value_transitive_l K hY W WY Y YW)).elim
  let limit : M.IsLimitOrdinal a := ⟨oa, nonempty, later⟩
  obtain ⟨V, hV⟩ := jh_value_exists_l K a
  have same : V = U := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xV
      obtain_dep ⟨i, ia, Y, hY, xY⟩ := (jh_limit_l K limit hV x).mp xV
      obtain_dep ⟨_, W, WU, hW⟩ := (read i).mp ia
      have eq := jh_value_unique_l K hY hW
      exact tr W WU x (eq ▸ xY)
    · intro xU
      obtain_dep ⟨i, ia, Y, _, hY, xY⟩ := cover x xU
      exact (jh_limit_l K limit hV x).mpr ⟨i, ia, Y, hY, xY⟩
  exact ⟨a, oa, same ▸ hV⟩

end YesMetaZFC.SetTheory.InnerModel
