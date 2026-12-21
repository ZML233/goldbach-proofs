import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.ClassShift
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.RealBlueprintCode

/-! # 同一个实数码在局部移位两端的读取 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem sharp_seed_layer_named_truth_l
    {Z : M.Models ZF} {S C X β k B : M.Domain}
    (d : SharpSeedLayerMap_d Z S C X β k) (bS : M.mem B S)
    {n : Nat} (φ : LpExpandedFormula n) (closed : φ.FreeClosed)
    (ρ : Env (rt_model_l C d.source_nonempty) n) (τ : Env (rt_model_l X d.target_nonempty) n)
    (edges : ∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) :
    lp_expanded_satisfies_l (fun y : (rt_model_l C d.source_nonempty).Domain => M.mem y.val B) ρ φ ↔
      lp_expanded_satisfies_l (fun y : (rt_model_l X d.target_nonempty).Domain => M.mem y.val B) τ φ := by
  let A := rt_model_l C d.source_nonempty
  let T := rt_model_l X d.target_nonempty
  have bb := d.seed_members B bS
  let b₀ : A.Domain := ⟨B, d.graph.input_mem_of_pairMember bb⟩
  let b₁ : T.Domain := ⟨B, d.graph.output_mem_of_pairMember bb⟩
  let name : Term (n + 1) := .newest
  let slots (i : Fin n) : Term (n + 1) := .bound i.succ
  let ψ := sharp_named_formula_m φ name slots
  have cp : ψ.FreeClosed := sharp_named_formula_closed_l φ closed name slots rfl (fun _ => rfl)
  have lhs := sharp_named_formula_sat_l (rt_model_ext_l Z.1 d.source_transitive d.source_nonempty)
    φ closed b₀ name slots (ρ.push b₀) ρ rfl (fun _ => rfl)
  have rhs := sharp_named_formula_sat_l (rt_model_ext_l Z.1 d.target_transitive d.target_nonempty)
    φ closed b₁ name slots (τ.push b₁) τ rfl (fun _ => rfl)
  exact lhs.symm.trans ((d.elementary ψ cp (ρ.push b₀) (τ.push b₁) (Fin.cases bb edges)).trans rhs)

/-- 实际坍塌图搬运原序数坐标和固定的实参数，实数谓词由原 Baire 集合解释。 -/
theorem sharp_lr_layer_parameter_truth_l (Z : M.Models ZF)
    {ω B S C X β k c R : M.Domain}
    (seed : Lr_seed_d Z ω B S) (d : SharpSeedLayerMap_d Z S C X β k)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    {n m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B)
    (φ : LpExpandedFormula (n + m)) (closed : φ.FreeClosed)
    (s a : Fin n → M.Domain) (edges : ∀ i, Rd_entry_d (s i) (a i) k) :
    let I := kp_pair_l (ZF.modelsKP Z)
    let L := rt_model_l C d.source_nonempty
    let N := rt_model_l X d.target_nonempty
    let bb := d.seed_members B seed.2.2.1
    let bc := d.graph.input_mem_of_pairMember bb
    let bx := d.graph.output_mem_of_pairMember bb
    let η := Internal.pr_env_l I (R := R) source.1.2.1 a r B
      (fun i => d.graph.output_mem_of_pairMember (edges i)) (fun i => d.target_transitive B bx (r i) (rb i)) bx
    let ρ : Env L (n + m) :=
      ⟨Fin.addCases (fun i => ⟨s i, d.graph.input_mem_of_pairMember (edges i)⟩)
        (fun i => ⟨r i, d.source_transitive B bc (r i) (rb i)⟩), fun _ => ⟨B, bc⟩⟩
    let τ : Env N (n + m) := ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
    lp_expanded_satisfies_l (fun y : L.Domain => M.mem y.val B) ρ φ ↔
      lp_expanded_satisfies_l (fun y : N.Domain => M.mem y.val B) τ φ := by
  dsimp only
  let I := kp_pair_l (ZF.modelsKP Z)
  let N := rt_model_l X d.target_nonempty
  let L := rt_model_l C d.source_nonempty
  have bS := seed.2.2.1
  have bb := d.seed_members B bS
  have bx := d.graph.output_mem_of_pairMember bb
  have bc := d.graph.input_mem_of_pairMember bb
  let η := Internal.pr_env_l I (R := R) source.1.2.1 a r B
    (fun i => d.graph.output_mem_of_pairMember (edges i)) (fun i => d.target_transitive B bx (r i) (rb i)) bx
  let τ : Env N (n + m) := ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
  let orders (i : Fin n) : L.Domain := ⟨s i, d.graph.input_mem_of_pairMember (edges i)⟩
  let parameters (i : Fin m) : L.Domain := ⟨r i, d.source_transitive B bc (r i) (rb i)⟩
  let ρ : Env L (n + m) := ⟨Fin.addCases orders parameters, fun _ => ⟨B, bc⟩⟩
  have inS (i : Fin m) : M.mem (r i) S := seed.2.1 B bS (r i) (rb i)
  have values (i : Fin (n + m)) : (τ.bound i).val = Fin.addCases a r i := by
    change Pr_values_l a r B i.castSucc = Fin.addCases a r i
    exact Fin.lastCases_castSucc i
  have graph (i : Fin (n + m)) : Rd_entry_d (ρ.bound i).val (τ.bound i).val k := by
    rw [values]
    refine Fin.addCases (m := n) (n := m)
      (motive := fun j => Rd_entry_d (ρ.bound j).val (Fin.addCases a r j) k) ?_ ?_ i
    · intro j
      have slot : ρ.bound (Fin.castAdd m j) = orders j := by
        change Fin.addCases (m := n) (n := m) (motive := fun _ => L.Domain)
          orders parameters (Fin.castAdd m j) = orders j
        exact Fin.addCases_left (m := n) (n := m) (motive := fun _ => L.Domain)
          (left := orders) (right := parameters) j
      rw [slot, Fin.addCases_left]
      exact edges j
    · intro j
      have slot : ρ.bound (Fin.natAdd n j) = parameters j := by
        change Fin.addCases (m := n) (n := m) (motive := fun _ => L.Domain)
          orders parameters (Fin.natAdd n j) = parameters j
        exact Fin.addCases_right (m := n) (n := m) (motive := fun _ => L.Domain)
          (left := orders) (right := parameters) j
      rw [slot, Fin.addCases_right]
      exact d.seed_members (r j) (inS j)
  exact sharp_seed_layer_named_truth_l d bS φ closed ρ τ graph

/-- 目标的实际蓝图产生一个内部实数码。坍塌图固定这一个码，并把同一位读取的
    目标公式真值送回源层。实数参数和谓词的命名集合均为原种子中的实际对象。 -/
theorem sharp_lr_blueprint_cross_layer_l (Z : M.Models ZF)
    {ω κ B S C X β k c R H J D U Q E P T A F : M.Domain}
    (seed : Lr_seed_d Z ω B S) (d : SharpSeedLayerMap_d Z S C X β k)
    (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (hHκ : M.MemberSubset H κ) (hHX : M.MemberSubset H X)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B U Q E P T J A F)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J D)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) :
    let I := kp_pair_l (ZF.modelsKP Z)
    let N := rt_model_l X d.target_nonempty
    let L := rt_model_l C d.source_nonempty
    let bb := d.seed_members B seed.2.2.1
    let bx := d.graph.output_mem_of_pairMember bb
    let bc := d.graph.input_mem_of_pairMember bb
    ∃ p V o x, Wt_seq_d I r p ∧ Sharp_seed_code_d I ω D p V ∧ M.IsOrdinalOne o ∧
      M.mem x B ∧ Lr_d Z x ∧ Rd_entry_d x x k ∧
      ∀ {n : Nat} (φ : LpExpandedFormula (n + m)), φ.FreeClosed →
        ∃ v, M.mem v ω ∧
          ∀ (s a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) H),
            (∀ i j, i < j → M.mem (a i) (a j)) →
            ∀ (edges : ∀ i, Rd_entry_d (s i) (a i) k),
              let η := Internal.pr_env_l I (R := R) source.1.2.1 a r B
                (fun i => hHX (a i) (ha i)) (fun i => d.target_transitive B bx (r i) (rb i)) bx
              let τ : Env N (n + m) :=
                ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
              let ρ : Env L (n + m) :=
                ⟨Fin.addCases (fun i => ⟨s i, d.graph.input_mem_of_pairMember (edges i)⟩)
                  (fun i => ⟨r i, d.source_transitive B bc (r i) (rb i)⟩), fun _ => ⟨B, bc⟩⟩
              (Rd_entry_d v o x ↔ lp_expanded_satisfies_l (fun y : N.Domain => M.mem y.val B) τ φ) ∧
              (Rd_entry_d v o x ↔ lp_expanded_satisfies_l (fun y : L.Domain => M.mem y.val B) ρ φ) := by
  dsimp only
  have bb := d.seed_members B seed.2.2.1
  have bx := d.graph.output_mem_of_pairMember bb
  obtain_dep ⟨p, V, o, x, params, code, one, hx, hxS, hxR, _, _, read⟩ :=
    sharp_lr_named_blueprint_code_l Z seed ord source d.target_transitive hHκ hHX bx
      family bp ind r rb d.target_nonempty
  refine ⟨p, V, o, x, params, code, one, hx, hxR, d.seed_members x hxS, ?_⟩
  intro n φ closed
  obtain_dep ⟨v, vω, truth⟩ := read (n := n) φ closed
  refine ⟨v, vω, fun s a ha inc edges => ?_⟩
  have target := truth a ha inc
  have transfer := sharp_lr_layer_parameter_truth_l Z seed d source r rb φ closed s a edges
  exact ⟨target, target.trans transfer.symm⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
