import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.NamedPredicate
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.Card.Arithmetic.PowerSet

/-! # 内部实数种子的 EM 公式码 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Relative Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 自然数位的特征图属于原内部 Baire 空间，因而也属于原实数种子。 -/
theoremₛ Sharp_seed_code_d.baire_l {ω B S D p U : M.Domain}
    (seed : Lr_seed_d Z ω B S) (code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U) :
    ∃ z o x, (∀ y, ¬ M.mem y z) ∧ M.IsOrdinalOne o ∧ M.mem x B ∧ M.mem x S ∧
      M.IsCharacteristicFunctionOf (kp_pair_l (ZF.modelsKP Z)) ω ω z o U x ∧
      ∀ i, Rd_entry_d i o x ↔ M.mem i U := by
  have hw : M.IsOmega ω := seed.1.1
  obtain_dep ⟨z, empty, zw⟩ := hw.1.1
  obtain_dep ⟨o, one, ow⟩ := hw.exists_ordinalOne_mem
  have distinct : o ≠ z := by
    intro eq
    obtain ⟨e, _, succ⟩ := one
    exact empty e (eq ▸ succ.predecessor_mem)
  classical
  obtainₛ x, xf, graph := ⟪i ∈ ω ↦ y ∈ ω | (i ∈ U ∧ y = o) ∨ (i ∉ U ∧ y = z)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i _
    by_cases hu : M.mem i U
    · exact ⟨o, Or.inl ⟨hu, rfl⟩⟩
    · exact ⟨z, Or.inr ⟨hu, rfl⟩⟩
  case unique =>
    intro i _ y v hy hv
    rcases hy with ⟨hy, rfl⟩ | ⟨hy, rfl⟩ <;> rcases hv with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
    · rfl
    · exact (hv hy).elim
    · exact (hy hv).elim
    · rfl
  case bound =>
    exact fun i y _ h => h.elim (fun h => h.2.symm ▸ ow) (fun h => h.2.symm ▸ zw)
  have hx : M.mem x B := (seed.1.2 x).mpr xf
  have char : M.IsCharacteristicFunctionOf (kp_pair_l (ZF.modelsKP Z)) ω ω z o U x := ⟨xf, graph⟩
  refine ⟨z, o, x, empty, one, hx, seed.2.1 B seed.2.2.1 x hx, char, fun i => ?_⟩
  constructor
  · intro edge
    rcases ((char.2 i o).mp edge).2 with yes | no
    · exact yes.1
    · exact (distinct no.2).elim
  · intro yes
    exact (char.2 i o).mpr ⟨((code i).mp yes).1, Or.inl ⟨yes, rfl⟩⟩

private theorem sharp_lr_named_formula_bits_l
    {ω κ c X R B H J D C Q E P T A F p U o x : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (trX : M.TransitiveSet X)
    (hHκ : M.MemberSubset H κ) (hHX : M.MemberSubset H X) (bx : M.mem B X)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B C Q E P T J A F)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J D) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    {m : Nat} {r : Fin m → M.Domain} (rb : ∀ i, M.mem (r i) B) (pr : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p)
    (code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U) (read : ∀ i, Rd_entry_d i o x ↔ M.mem i U)
    (nx : Nonempty {x // M.mem x X})
    {n : Nat} (φ : LpExpandedFormula (n + m)) (closed : φ.FreeClosed) :
    ∃ v, M.mem v ω ∧
      ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) H),
        (∀ i j, i < j → M.mem (a i) (a j)) →
        let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 a r B
          (fun i => hHX (a i) (ha i)) (fun i => trX B bx (r i) (rb i)) bx
        let ρ : Env (rt_model_l X nx) (n + m) :=
          ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
        (Rd_entry_d v o x ↔ lp_expanded_satisfies_l
          (fun y : (rt_model_l X nx).Domain => M.mem y.val B) ρ φ) := by
  let N := rt_model_l X nx
  let b : N.Domain := ⟨B, bx⟩
  have hBX : M.MemberSubset B X := trX B bx
  let name : Term (n + m + 1) := .bound (Fin.last (n + m))
  let slots (i : Fin (n + m)) : Term (n + m + 1) := .bound i.castSucc
  let ψ : Formula 1 (n + m + 1) := sharp_named_formula_m φ name slots
  have cp : ψ.FreeClosed := sharp_named_formula_closed_l φ closed name slots rfl (fun _ => rfl)
  obtain_dep ⟨v, vω, truth⟩ := code.read_formula_l Z hw ord source hHκ hHX hBX bx
    family bp ind r rb pr ψ cp nx
  refine ⟨v, vω, fun a ha inc => ?_⟩
  let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 a r B
    (fun i => hHX (a i) (ha i)) (fun i => hBX (r i) (rb i)) bx
  let τ : Env N (n + m + 1) := ⟨η.bound, η.free⟩
  let ρ : Env N (n + m) := ⟨fun i => η.bound i.castSucc, fun _ => b⟩
  have named : name.eval τ = b := by
    apply Subtype.ext
    change Pr_values_l a r B (Fin.last (n + m)) = B
    exact Fin.lastCases_last
  have ext := rt_model_ext_l Z.1 trX nx
  have semantic : Formula.satisfies τ ψ ↔
      lp_expanded_satisfies_l (fun y : N.Domain => M.mem y.val B) ρ φ :=
    sharp_named_formula_sat_l ext φ closed b name slots τ ρ named (fun _ => rfl)
  exact (read v).trans ((truth a ha inc).trans semantic)

/-- 保留实数码的特征函数图。各位读取命名公式及原内部蓝图任务。 -/
theoremₛ sharp_lr_named_blueprint_characteristic_code_l
    {ω κ c X R B S H J D C Q E P T A F : M.Domain}
    (seed : Lr_seed_d Z ω B S) (ord : M.IsOrdinal κ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (trX : M.TransitiveSet X)
    (hHκ : M.MemberSubset H κ) (hHX : M.MemberSubset H X) (bx : M.mem B X)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B C Q E P T J A F)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J D) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B)
    (nx : Nonempty {x // M.mem x X}) :
    ∃ p U o x, Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p ∧ Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U ∧ M.IsOrdinalOne o ∧
      M.mem x B ∧ M.mem x S ∧ Lr_d Z x ∧
      (∃ z, (∀ y, ¬ M.mem y z) ∧ M.IsCharacteristicFunctionOf (kp_pair_l (ZF.modelsKP Z)) ω ω z o U x) ∧
      (∀ i, Rd_entry_d i o x ↔ M.mem i U) ∧
      (∀ a n q v j, M.mem n ω → Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q → Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v →
        Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j a n p → (Rd_entry_d v o x ↔ M.mem j D)) ∧
      ∀ {n : Nat} (φ : LpExpandedFormula (n + m)), φ.FreeClosed →
        ∃ v, M.mem v ω ∧
          ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) H),
            (∀ i j, i < j → M.mem (a i) (a j)) →
            let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 a r B
              (fun i => hHX (a i) (ha i)) (fun i => trX B bx (r i) (rb i)) bx
            let ρ : Env (rt_model_l X nx) (n + m) :=
              ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
            (Rd_entry_d v o x ↔ lp_expanded_satisfies_l
              (fun y : (rt_model_l X nx).Domain => M.mem y.val B) ρ φ) := by
  let K := ZF.modelsKP Z
  obtain ⟨p, pr⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) K r
  obtain ⟨U, code⟩ := sharp_seed_code_exists_l Z ω D p
  obtain_dep ⟨z, o, x, empty, one, hx, hs, characteristic, read⟩ := code.baire_l Z seed
  refine ⟨p, U, o, x, pr, code, one, hx, hs, lr_real_l Z seed.1 hx,
    ⟨z, empty, characteristic⟩, read, ?_, ?_⟩
  · intro a n q v j hn num bit task
    exact (read v).trans (code.read_task_l Z seed.1.1 hn num bit task)
  · intro n φ closed
    exact sharp_lr_named_formula_bits_l Z seed.1.1 ord source trX hHκ hHX bx
      family bp ind rb pr code read nx (n := n) φ closed

/-- 对给定的有限实参数列，先构造一个内部实数。它的各位统一读取所有元数的
    扩展语言公式和任意等长的递增不可分辨元组。谓词由实际 Baire 集合解释。 -/
theoremₛ sharp_lr_named_blueprint_code_l
    {ω κ c X R B S H J D C Q E P T A F : M.Domain}
    (seed : Lr_seed_d Z ω B S) (ord : M.IsOrdinal κ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (trX : M.TransitiveSet X)
    (hHκ : M.MemberSubset H κ) (hHX : M.MemberSubset H X) (bx : M.mem B X)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B C Q E P T J A F)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J D) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B)
    (nx : Nonempty {x // M.mem x X}) :
    ∃ p U o x, Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p ∧ Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U ∧ M.IsOrdinalOne o ∧
      M.mem x B ∧ M.mem x S ∧ Lr_d Z x ∧
      (∀ i, Rd_entry_d i o x ↔ M.mem i U) ∧
      (∀ a n q v j, M.mem n ω → Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q → Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v →
        Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j a n p → (Rd_entry_d v o x ↔ M.mem j D)) ∧
      ∀ {n : Nat} (φ : LpExpandedFormula (n + m)), φ.FreeClosed →
        ∃ v, M.mem v ω ∧
          ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) H),
            (∀ i j, i < j → M.mem (a i) (a j)) →
            let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 a r B
              (fun i => hHX (a i) (ha i)) (fun i => trX B bx (r i) (rb i)) bx
            let ρ : Env (rt_model_l X nx) (n + m) :=
              ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
            (Rd_entry_d v o x ↔ lp_expanded_satisfies_l
              (fun y : (rt_model_l X nx).Domain => M.mem y.val B) ρ φ) := by
  obtain_dep ⟨p, U, o, x, pr, code, one, hx, hs, hxR, _, bits, tasks, read⟩ :=
    sharp_lr_named_blueprint_characteristic_code_l Z seed ord source trX hHκ hHX bx family bp ind r rb nx
  exact ⟨p, U, o, x, pr, code, one, hx, hs, hxR, bits, tasks, read⟩

end YesMetaZFC.SetTheory.InnerModel
