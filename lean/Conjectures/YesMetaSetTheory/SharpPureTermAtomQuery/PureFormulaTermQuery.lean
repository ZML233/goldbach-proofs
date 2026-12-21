import Conjectures.YesMetaSetTheory.SharpPureTermAtomQuery.PureFormulaQuery
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaTruth
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintTermFormula

/-! # Reading the original finite-support term values through the actual query relation -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section Syntax

variable (I : kpair_convention_l.Interpretation M)
variable {ω T : M.Domain} {d n : Nat}

/-- Close the existing term-value formula's last slot by defining the empty set.
Only the original d support slots now receive ordinal indiscernibles. -/
private noncomputable def sharp_empty_term_formula_m (φ : Formula 0 n)
    (ts : Fin n → Wt_term_m (Fin d) (St_label_m I ω T)) : Formula 0 d :=
  .existsE (.conj (source_core_l (Formula.isEmpty .newest))
    (st_apply_m (bl_term_formula_m I φ ts) (fun i => (.bound i : Term d).weaken) .newest))

private theoremₛ sharp_empty_term_formula_closed_l (φ : Formula 0 n) (closed : φ.FreeClosed)
    (ts : Fin n → Wt_term_m (Fin d) (St_label_m I ω T)) :
    (sharp_empty_term_formula_m I φ ts).FreeClosed :=
  ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl),
    st_apply_closed_l _ (bl_term_formula_closed_l I φ closed ts) _ (fun _ => rfl) _ rfl⟩

private noncomputable def sharp_query_atom_m (member : Bool) : Formula 0 2 :=
  if member then .mem (.bound 0) (.bound 1) else st_eq_m (.bound 0) (.bound 1)

/-- The original equality or membership test on two normalized Skolem terms. -/
noncomputable def sharp_term_query_m (member : Bool)
    (s t : Wt_term_m (Fin d) (St_label_m I ω T)) : Formula 0 d :=
  sharp_empty_term_formula_m I (sharp_query_atom_m member) (Fin.cases s (fun _ => t))

theoremₛ sharp_term_query_closed_l (member : Bool)
    (s t : Wt_term_m (Fin d) (St_label_m I ω T)) :
    (sharp_term_query_m I member s t).FreeClosed := by
  apply sharp_empty_term_formula_closed_l
  cases member
  · exact st_eq_closed_l _ _ rfl rfl
  · exact ⟨rfl, rfl⟩

end Syntax

variable (Z : M.Models ZF)

include Z in
private theoremₛ sharp_empty_term_formula_sat_l
    {ω c X R B C S T D K : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (empty : ∀ x, ¬ M.mem x B) {n d : Nat} (φ : Formula 0 n)
    (ts : Fin n → Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) d)
    (xs : Fin n → {x // M.mem x X})
    (val : ∀ i, Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (fun j => (ρ.bound j).val) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) (ts i)) (xs i).val) :
    (Definitional.Semantics.satisfies Semantics.interpretation) ρ (sharp_empty_term_formula_m (kp_pair_l (ZF.modelsKP Z)) φ ts) ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (⟨xs, ρ.free⟩ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) n) φ := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1
  let b : N.Domain := ⟨B, weak.point⟩
  let ψ := bl_term_formula_m (kp_pair_l (ZF.modelsKP Z)) φ ts
  have ext := smem_ext_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 tr Z.1
  have hb (x : N.Domain) : ¬ N.mem x b :=
    fun hx => empty x.val ((smem_member_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 x b).mp hx)
  have default (u : N.Domain) :
      (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push u) (source_core_l (Formula.isEmpty .newest)) ↔ u = b := by
    refine (source_core_sat_l _ (ρ.push u)).trans
      ((Formula.satisfies_isEmpty_iff (ρ.push u) .newest).trans ?_)
    change (∀ x, ¬ N.mem x u) ↔ u = b
    exact ⟨fun hu => ext.eq_of_same_members u b (fun x => iff_of_false (hu x) (hb x)),
      fun h => h.symm ▸ hb⟩
  have applied (u : N.Domain) :
      (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push u) (st_apply_m ψ (fun i => (.bound i : Term d).weaken) .newest) ↔
        (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m ρ.free ρ.bound u) ψ := by
    have free : (ρ.push u).free = ρ.free := rfl
    have inputs : (fun i : Fin d => (.bound i : Term d).weaken.eval (ρ.push u)) = ρ.bound :=
      funext fun i => (Definitional.Term.eval_weaken ρ u (.bound i)).trans (Term.eval_bound ρ i)
    have output : (.newest : Term (d + 1)).eval (ρ.push u) = u :=
      Definitional.Term.eval_newest ρ u
    refine (st_apply_sat_l (ρ.push u) ψ (fun i => (.bound i : Term d).weaken) .newest).trans ?_
    rw [St_pred_d, free, inputs, output]
  change (∃ u : N.Domain, (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push u) (source_core_l (Formula.isEmpty .newest)) ∧
    (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push u) (st_apply_m ψ (fun i => (.bound i : Term d).weaken) .newest)) ↔ _
  refine (exists_congr fun u => and_congr (default u) (applied u)).trans ?_
  have coords (i : Fin n) : Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (fun j => ((St_env_m ρ.free ρ.bound b).bound j.castSucc).val)
      (St_realize_m (kp_pair_l (ZF.modelsKP Z)) (ts i)) (xs i).val := by
    simpa only [St_env_m, Fin.lastCases_castSucc] using val i
  have last : (St_env_m ρ.free ρ.bound b).bound (Fin.last d) = b := by
    change Fin.lastCases (motive := fun _ => N.Domain) b ρ.bound (Fin.last d) = b
    exact Fin.lastCases_last (motive := fun _ => N.Domain) (last := b) (cast := ρ.bound)
  exact (show (∃ u, u = b ∧ (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m ρ.free ρ.bound u) ψ) ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m ρ.free ρ.bound b) ψ from
    ⟨fun ⟨_, hu, truth⟩ => hu ▸ truth, fun truth => ⟨b, rfl, truth⟩⟩).trans
    (bl_term_formula_sat_l (kp_pair_l (ZF.modelsKP Z)) Z hw src tr weak φ ts (St_env_m ρ.free ρ.bound b) last xs coords)

include Z in
/-- The same row can be read in L and, using the original program certificate,
    as the original closed formula on an actual source tuple. -/
theoremₛ Sharp_query_table_d.formula_on_tuple_l
    {ω c X R B u H D G a l F r n q b s : M.Domain}
    {hn : Nonempty {x // M.mem x X}}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (sub : M.MemberSubset H X) (uX : M.mem u X)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    {d : Nat} {φ : Formula 0 d} {v : Fin d → M.Domain}
    (ρ : Env (rt_model_l X hn) d) (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (compile : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F r v φ) (nw : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (bit : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n b)
    (hs : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n)
    (read : ∀ i, Rd_entry_d (v i) (ρ.bound i).val s) :
    Rd_entry_d a n G ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ :=
  (table.read_l Z ha nw bound num bit).trans
    (code.formula_bit_on_tuple_l Z hw src sub uX ind ρ ha compile nw bound num bit hs inc read)

include Z in
/-- At a common ordered support, the program row gives equality or membership of
    the exact weak Skolem values used in the existing blueprint atom comparison. -/
theoremₛ Sharp_query_table_d.term_atom_on_tuple_l
    {ω c X R B C S T Dw K H D G a l F r n q b e : M.Domain}
    {hn : Nonempty {x // M.mem x X}}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T Dw K) (empty : ∀ x, ¬ M.mem x B)
    (sub : M.MemberSubset H X) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    {d : Nat} {v : Fin d → M.Domain}
    (ρ : Env (rt_model_l X hn) d) (member : Bool)
    (s t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T))
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (compile : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F r v (sharp_term_query_m (kp_pair_l (ZF.modelsKP Z)) member s t))
    (nw : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (bit : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n b)
    (tuple : Fn0_d n H e) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e n)
    (read : ∀ i, Rd_entry_d (v i) (ρ.bound i).val e)
    {x y : {x // M.mem x X}}
    (sx : Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (fun j => (ρ.bound j).val) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) s) x.val)
    (ty : Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (fun j => (ρ.bound j).val) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) y.val) :
    Rd_entry_d a n G ↔ if member then M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val y.val R else x.val = y.val := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1
  let η : Env N d := ⟨ρ.bound, ρ.free⟩
  let φ := sharp_term_query_m (kp_pair_l (ZF.modelsKP Z)) member s t
  let xs : Fin 2 → N.Domain := Fin.cases x (fun _ => y)
  let ts : Fin 2 → Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T) := Fin.cases s (fun _ => t)
  have transfer : (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) η φ :=
    (pure_raise_sat_l φ ρ).symm.trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src hn (pure_raise_m φ) ρ).trans (pure_raise_sat_l φ η))
  have value : (Definitional.Semantics.satisfies Semantics.interpretation) η φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨xs, η.free⟩ : Env N 2) (sharp_query_atom_m member) :=
    sharp_empty_term_formula_sat_l Z hw src tr weak empty (sharp_query_atom_m member) ts η xs
      (by
        intro i
        have assignment : (fun j : Fin d => (η.bound j).val) = (fun j => (ρ.bound j).val) := rfl
        rw [assignment]
        refine Fin.cases ?_ (fun j => ?_) i
        · have term : ts 0 = s :=
            Fin.cases_zero (motive := fun _ : Fin 2 => Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T))
              (zero := s) (succ := fun _ => t)
          have point : xs 0 = x :=
            Fin.cases_zero (motive := fun _ : Fin 2 => N.Domain) (zero := x) (succ := fun _ => y)
          rw [term, point]
          exact sx
        · have term : ts j.succ = t :=
            Fin.cases_succ (motive := fun _ : Fin 2 => Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T))
              (zero := s) (succ := fun _ => t) j
          have point : xs j.succ = y :=
            Fin.cases_succ (motive := fun _ : Fin 2 => N.Domain) (zero := x) (succ := fun _ => y) j
          rw [term, point]
          exact ty)
  refine (table.formula_on_tuple_l Z code hw src sub weak.point ind ρ
    ha compile nw bound num bit tuple inc read).trans (transfer.trans (value.trans ?_))
  cases member
  · exact (st_eq_sat_l (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 tr Z.1)
      (⟨xs, η.free⟩ : Env N 2) (.bound 0) (.bound 1)).trans
        ⟨congrArg Subtype.val, Subtype.ext⟩
  · rfl

end YesMetaZFC.SetTheory.InnerModel
