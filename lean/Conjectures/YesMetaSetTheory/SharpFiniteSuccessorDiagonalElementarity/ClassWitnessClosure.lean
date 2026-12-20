import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassCollection

/-! # 类谓词并类的有限见证族在一个秩切片内闭合 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {k : Nat} (P : UnarySchema k) (π : Env M k)


private def lp_witness_env_l {n} (η : Env ((lp_predicate_structure_l Z P π)) n) : Env M (n + k) :=
  ⟨Fin.addCases (fun i => (η.bound i).val) π.bound, π.free⟩

private theoremₛ lp_witness_query_l {n} (q : UnarySchema n) :
    ∃ ψ : UnarySchema (n + k), ∀ (η : Env ((lp_predicate_structure_l Z P π)) n) (y : M.Domain),
      ψ.denote (lp_witness_env_l Z P π η) y ↔ ∃ h : Lp_d P π y, q.denote η ⟨y, h⟩ := by
  let v (i : Fin k) : Term (n + k + 1) := .bound (i.natAdd n).succ
  let w : Fin (n + 1) → Term (n + k + 1) :=
    Fin.cases .newest (fun i => .bound (i.castAdd k).succ)
  let f := source_core_l q.code.erase
  have cf := source_core_closed_l q.code.erase q.code.closed
  let body := lp_class_rel_m P f v w
  let guard := lp_m P v .newest
  have cb : body.FreeClosed :=
    lp_class_rel_closed_l P f cf v w (fun _ => rfl) (Fin.cases rfl (fun _ => rfl))
  have cg : guard.FreeClosed := lp_m_freeClosed P v _ (fun _ => rfl) rfl
  let ψ : UnarySchema (n + k) := ⟨closedₛ[⟨cg, cb⟩] .conj guard body⟩
  refine ⟨ψ, fun η y => ?_⟩
  let θ := lp_witness_env_l Z P π η
  have params : (⟨fun i => (v i).eval (θ.push y), (θ.push y).free⟩ : Env M k) = π := by
    change (⟨fun i => θ.bound (i.natAdd n), θ.free⟩ : Env M k) = ⟨π.bound, π.free⟩
    rw [Env.mk.injEq]
    refine ⟨funext fun i => ?_, rfl⟩
    change Fin.addCases (fun j : Fin n => (η.bound j).val) π.bound (i.natAdd n) = π.bound i
    exact Fin.addCases_right i
  have read (hy : Lp_d P π y) : Formula.satisfies (θ.push y) body ↔ q.denote η ⟨y, hy⟩ := by
    have coords : ∀ i, (w i).eval (θ.push y) = ((η.push ⟨y, hy⟩).bound i).val := by
      refine Fin.cases rfl (fun i => ?_)
      change Fin.addCases (fun j : Fin n => (η.bound j).val) π.bound (i.castAdd k) = (η.bound i).val
      exact Fin.addCases_left i
    exact (lp_class_rel_sat_l Z P π f cf v w _ _ params coords).trans
      ((source_core_sat_l q.code.erase (η.push ⟨y, hy⟩)).trans (UnarySchema.denote_iff q η _).symm)
  change ψ.denote θ y ↔ _
  simp only [ψ, guard, schema_eval, Formula.satisfies_conj_iff, lp_sat_l (ZF.modelsKP Z),
    params, Definitional.Term.eval_newest]
  exact ⟨fun ⟨hy, h⟩ => ⟨hy, (read hy).mp h⟩, fun ⟨hy, h⟩ => ⟨hy, (read hy).mpr h⟩⟩

private theoremₛ lp_witness_queries_l (Φ : Lr_family) :
    ∃ Ψ : Lr_family, ∀ (V : M.Domain) (U : ((lp_model_l Z P π)).Domain),
      (∀ i, M.mem (π.bound i) V) →
      (∀ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x U ↔ M.mem x.val V) →
      Lr_step_d Ψ V V → ∀ q ∈ Φ, ∀ η : Env ((lp_predicate_structure_l Z P π)) q.1,
        (∀ i, ((lp_model_l Z P π)).mem (η.bound i) U) → (∃ x, q.2.denote η x) →
        ∃ x : ((lp_predicate_structure_l Z P π)).Domain, ((lp_model_l Z P π)).mem x U ∧ q.2.denote η x := by
  induction Φ with
  | nil => exact ⟨[], fun _ _ _ _ _ q hq => (List.not_mem_nil hq).elim⟩
  | cons head tail ih =>
    obtain ⟨n, q⟩ := head
    obtain ⟨ψ, read⟩ := lp_witness_query_l Z P π q
    obtain ⟨Ψ, assemble⟩ := ih
    refine ⟨⟨n + k, ψ⟩ :: Ψ, fun V U hπ cut close f hf => ?_⟩
    rcases List.mem_cons.mp hf with eq | member
    · subst f
      rintro η params ⟨x, hx⟩
      let θ := lp_witness_env_l Z P π η
      have bound : ∀ i, M.mem (θ.bound i) V := by
        refine Fin.addCases (fun i => ?_) (fun i => ?_)
        · simpa only [θ, lp_witness_env_l, Fin.addCases_left] using (cut (η.bound i)).mp (params i)
        · simpa only [θ, lp_witness_env_l, Fin.addCases_right] using hπ i
      obtain ⟨y, hyV, hy⟩ := close ⟨n + k, ψ⟩ (List.mem_cons_self ..) θ bound
        ⟨x.val, (read η x.val).mpr ⟨x.property, hx⟩⟩
      obtain ⟨hyL, hy⟩ := (read η y).mp hy
      exact ⟨⟨y, hyL⟩, (cut ⟨y, hyL⟩).mpr hyV, hy⟩
    · exact assemble V U hπ cut (fun a ha => close a (List.mem_cons_of_mem _ ha)) f member

/-- 一个包含给定源集和有限参数的实际秩切片，同时满足指定带谓词公式的见证查询。 -/
theoremₛ lp_predicate_closed_rank_l (Φ : Lr_family) {n} (v : Fin n → ((lp_model_l Z P π)).Domain)
    (D : ((lp_model_l Z P π)).Domain) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ (r V : M.Domain) (U : ((lp_model_l Z P π)).Domain), V_d I r V ∧ M.IsLimitOrdinal r ∧ ((lp_model_l Z P π)).mem D U ∧
      (∀ i, ((lp_model_l Z P π)).mem (v i) U) ∧ ((lp_model_l Z P π)).TransitiveSet U ∧
      (∀ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x U ↔ M.mem x.val V) ∧
      ∀ q ∈ Φ, ∀ η : Env ((lp_predicate_structure_l Z P π)) q.1,
        (∀ i, ((lp_model_l Z P π)).mem (η.bound i) U) → (∃ x, q.2.denote η x) →
        ∃ x : ((lp_predicate_structure_l Z P π)).Domain, ((lp_model_l Z P π)).mem x U ∧ q.2.denote η x := by
  let h := ZF.modelsKP Z
  let I := kp_pair_l h
  obtain ⟨Ψ, assemble⟩ := lp_witness_queries_l Z P π Φ
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  obtain_dep ⟨C, cover⟩ := kp_finite_cover_l h
    (D.val :: (List.ofFn π.bound ++ List.ofFn (fun i => (v i).val)))
  obtain_dep ⟨r, V, rank, lim, cV, close⟩ := ZF.lr_closed_layer_l I Z hw Ψ C
  have tr := v_transitive_l I rank
  have dV := tr C cV D.val (cover D.val (List.mem_cons_self ..)).2
  have pV (i : Fin k) : M.mem (π.bound i) V :=
    tr C cV _ (cover _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))).2
  have vV (i : Fin n) : M.mem (v i).val V :=
    tr C cV _ (cover _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))).2
  obtain_dep ⟨U, hU, members⟩ := lp_rank_cut_l Z (φ := P) (ρ := π) rank
  let X : ((lp_model_l Z P π)).Domain := ⟨U, hU⟩
  have cut (x : ((lp_model_l Z P π)).Domain) : ((lp_model_l Z P π)).mem x X ↔ M.mem x.val V :=
    (members x.val).trans (and_iff_left x.property)
  exact ⟨r, V, X, rank, lim, (cut D).mpr dV, fun i => (cut (v i)).mpr (vV i),
    fun x hx y hy => (cut y).mpr (tr x.val ((cut x).mp hx) y.val hy),
    cut, assemble V X pV cut close⟩

end YesMetaZFC.SetTheory.InnerModel
