import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowQuery

/-! # 可分离的两项有限程序证书 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- 实际等号程序在任意编码传递源上读取两行的同一值。 -/
set_predicate Bl_query_eq_program_d / bl_query_eq_program_m (ω B o p l w k v d h a n) in M using J, ext :=
  ⟪n ∈ ω ∧ d ∈ n ∧ ∃ len F r, Sformula_d(ω, a, len, F, r) ∧ Sbound_d(F, n) ∧
    (∀ c X R, smem_sat_l(c, X, R) → Formula.satisfies_isTransitive_iff(X) → B ∈ X →
      (∀ x, x ∉ B) → (∀ s f, fn0_sat_l(n, X, s) → bl_query_place_sat_l(h, s, f) →
        (sft_query_sat_l(ω, X, R, a, s) ↔ ∃ x y, ep_eval_sat_l(ω, c, X, B, o, p, l, w, f, x) ∧
          ep_eval_sat_l(ω, c, X, B, o, p, k, v, f, y) ∧ x = y)))⟫

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- 实际成员程序在同一赋值上读取两行的原成员关系。 -/
set_predicate Bl_query_mem_program_d / bl_query_mem_program_m (ω B o p l w k v d h a n) in M using J, ext :=
  ⟪n ∈ ω ∧ d ∈ n ∧ ∃ len F r, Sformula_d(ω, a, len, F, r) ∧ Sbound_d(F, n) ∧
    (∀ c X R, smem_sat_l(c, X, R) → Formula.satisfies_isTransitive_iff(X) → B ∈ X →
      (∀ x, x ∉ B) → (∀ s f, fn0_sat_l(n, X, s) → bl_query_place_sat_l(h, s, f) →
        (sft_query_sat_l(ω, X, R, a, s) ↔ ∃ x y, ep_eval_sat_l(ω, c, X, B, o, p, l, w, f, x) ∧
          ep_eval_sat_l(ω, c, X, B, o, p, k, v, f, y) ∧ x ∈ y)))⟫

variable (Z : M.Models ZF)

private theoremₛ bl_query_coords_l {d : Nat} {d₀ n s X R c : M.Domain}
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (nd : Num_d d d₀) (dn : M.mem d₀ n) (on : M.IsOrdinal n)
    (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) :
    ∃ coords : Fin d → (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1).Domain,
      ∀ j q, Num_d j.val q → Rd_entry_d q (coords j).val s := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
  refine wt_collect_l (P := fun (j : Fin d) (x : N.Domain) =>
    ∀ q, Num_d j.val q → Rd_entry_d q x.val s) ?_
  intro j
  obtain_dep ⟨q, nq⟩ := num_exists_l (ZF.modelsKP Z) j.val
  have qn := on.transitive d₀ dn q (num_lt_l Z.1 nq nd j.isLt)
  obtain_dep ⟨x, hx, qx⟩ := sf.2.2 q qn
  exact ⟨⟨x, hx⟩, fun r nr => num_unique_l Z.1 nq nr ▸ qx⟩

/-- 在全部模型对象上检查的证书仍是一阶公式。
由原行反编译和实际 AST 编译产生每个内部行对的证书。 -/
theoremₛ bl_query_programs_exists_l
    {ω α B B₀ A o p l w k v a i m len F r
      a' i' m' len' F' r' d₀ h : M.Domain} {d : Nat}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (label : KPair_d M l a i) (iω : M.mem i ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (label' : KPair_d M k a' i') (iω' : M.mem i' ω)
    (form' : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' len' F' r')
    (mω' : M.mem m' ω) (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m' A)
    (nd : Num_d d d₀) (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d₀ h) :
    (∃ eq n, Bl_query_eq_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d₀ h eq n) ∧
    (∃ mem n, Bl_query_mem_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d₀ h mem n) := by
  have dnω := num_mem_l Z.1 hw nd
  have make (member : Bool) :
      ∃ a₀ n len₀ F₀ r₀, M.mem n ω ∧ M.mem d₀ n ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a₀ len₀ F₀ r₀ ∧
        Sbound_d (kp_pair_l (ZF.modelsKP Z)) F₀ n ∧
        ∀ {c X R : M.Domain} (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
          (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B), ∀ s f,
          Fn0_d n X s → Bl_query_place_d h s f →
          (Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω X R a₀ s ↔
            ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
              Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧
              (if member then M.mem x y else x = y)) := by
    obtain_dep ⟨φ, a₀, len₀, F₀, r₀, params, closed, form₀, nums, compile, read⟩ :=
      bl_row_query_program_l Z hw standard abc base label iω form mω word
        label' iω' form' mω' word' nd support member
    obtain_dep ⟨n, nw, bound, dn, _⟩ := sbound_above_l (kp_pair_l (ZF.modelsKP Z)) Z hw form₀.2.1 dnω dnω
    refine ⟨a₀, n, len₀, F₀, r₀, nw, dn, form₀, bound, ?_⟩
    intro c X R source tr hB empty s f sf place
    have fn := fn0_function_l (ZF.modelsKP Z) sf
    obtain_dep ⟨coords, entries⟩ := bl_query_coords_l Z source nd dn (hw.members_areOrdinals (ZF.modelsKP Z) n nw) fn
    exact read source tr hB empty nw bound fn place coords entries
  constructor
  · obtain_dep ⟨a₀, n, len₀, F₀, r₀, nw, dn, form₀, bound, read⟩ := make false
    refine ⟨a₀, n, nw, dn, len₀, F₀, r₀, form₀, bound, ?_⟩
    intro c X R source tr hB empty s f sf place
    refine (read source tr hB empty s f sf place).trans ⟨?_, ?_⟩
    · rintro ⟨x, y, left, right, same⟩
      change x = y at same
      subst y
      exact ⟨x, x, left, right, fun _ => Iff.rfl⟩
    · rintro ⟨x, y, left, right, same⟩
      exact ⟨x, y, left, right, Z.1.eq_of_same_members x y same⟩
  · obtain_dep ⟨a₀, n, len₀, F₀, r₀, nw, dn, form₀, bound, read⟩ := make true
    exact ⟨a₀, n, nw, dn, len₀, F₀, r₀, form₀, bound,
      fun c X R source tr hB empty s f sf place => read source tr hB empty s f sf place⟩

end YesMetaZFC.SetTheory.Internal
