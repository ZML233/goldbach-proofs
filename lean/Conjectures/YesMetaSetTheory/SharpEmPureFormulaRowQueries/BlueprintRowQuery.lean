import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowAtom
import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable

/-! # 成对行原子的实际有限程序 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)

/-- 一个实际有限赋值读取原 AST 编译证书。 -/
theoremₛ Scompile_d.finite_query_l
    {ω c X R a len F r n s : M.Domain} {d : Nat}
    {φ : Formula 0 d} {v : Fin d → M.Domain}
    (hw : M.IsOmega ω) (source : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F r)
    (compile : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω len F r v φ)
    (nw : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (u : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.2.1).Domain)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.2.1) d)
    (entries : ∀ j, Rd_entry_d (v j) (ρ.bound j).val s) :
    Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω X R a s ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ := by
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sf u.property
  obtainₛ A, hA := ⟪n ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  have sub : M.MemberSubset n ω := hw.transitive (ZF.modelsKP Z) n nw
  have self : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨sf.1.1, fun i x =>
    ⟨fun h => ⟨sf.input_mem_of_pairMember h, h⟩, And.right⟩⟩
  have agree := senv_fill_agree_l (kp_pair_l (ZF.modelsKP Z)) sub self fill
  have finite := sft_query_l Z (R := R) form nw bound hA ((hA s).mpr sf)
  have full := ssat_spaces_l (kp_pair_l (ZF.modelsKP Z)) Z (R := R) form.2.1 bound hA hE (fun _ h => h)
    sub form.2.2 ((hA s).mpr sf) ((hE f).mpr ff) agree
  have read (j : Fin d) : Rd_entry_d (v j) (ρ.bound j).val f :=
    (fill.2 _ _).mpr ⟨sub _ (sf.input_mem_of_pairMember (entries j)),
      Or.inl ⟨sf.input_mem_of_pairMember (entries j), entries j⟩⟩
  exact finite.trans (full.trans (compile X R source.2.1 E hE f ((hE f).mpr ff) ρ read))

/-- 两个实际行的等号或成员原子编译为实际内部程序。
同一程序同时读取每个编码传递源及其共同支撑赋值。 -/
theoremₛ bl_row_query_program_l
    {ω α B B₀ A o p l w k v a i m len F r
      a' i' m' len' F' r' d₀ h : M.Domain} {d : Nat}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (label : KPair_d M l a i) (iω : M.mem i ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (label' : KPair_d M k a' i') (iω' : M.mem i' ω)
    (form' : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' len' F' r')
    (mω' : M.mem m' ω) (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m' A)
    (nd : Num_d d d₀) (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d₀ h)
    (member : Bool) :
    ∃ (φ : Formula 0 d) (a₀ len₀ F₀ r₀ : M.Domain) (coordsCode : Fin d → M.Domain),
      φ.FreeClosed ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a₀ len₀ F₀ r₀ ∧
      (∀ j, Num_d j.val (coordsCode j)) ∧
      Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω len₀ F₀ r₀ coordsCode φ ∧
      ∀ {c X R n s f : M.Domain} (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
        (tr : M.TransitiveSet X) (hB : M.mem B X)
        (empty : ∀ x, ¬ M.mem x B)
        (nw : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F₀ n)
        (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
        (place : Bl_query_place_d h s f)
        (coords : Fin d → (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1).Domain)
        (entries : ∀ j q, Num_d j.val q → Rd_entry_d q (coords j).val s),
        Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω X R a₀ s ↔
          ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
            Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧
            (if member then M.mem x y else x = y) := by
  obtain_dep ⟨φ, closed, atomRead⟩ := bl_row_atom_formula_l Z hw standard abc base label iω form mω word
    label' iω' form' mω' word' nd support member
  obtain_dep ⟨a₀, len₀, F₀, r₀, coordsCode, form₀, nums, compile⟩ :=
    source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hw φ closed
  refine ⟨φ, a₀, len₀, F₀, r₀, coordsCode, closed, form₀, nums, compile, ?_⟩
  intro c X R n s f source tr hB empty nw bound sf place coords entries
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
  let u : N.Domain := ⟨B, hB⟩
  let ρ : Env N d := ⟨coords, fun _ => u⟩
  exact (compile.finite_query_l Z hw source.1 form₀ nw bound sf u ρ
    (fun j => entries j _ (nums j))).trans
      (atomRead source tr hB empty sf place coords entries)

end YesMetaZFC.SetTheory.Internal
