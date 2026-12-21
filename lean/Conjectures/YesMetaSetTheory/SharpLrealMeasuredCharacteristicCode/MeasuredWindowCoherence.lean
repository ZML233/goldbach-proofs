import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredCode
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredBlueprintComparison

/-! # 同一实数种子在两个实际测度窗口中的读回 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

namespace SharpSeedMeasuredCharacteristicCode_d

variable {ω B S D D' p p' V V' o o' x x' : M.Domain}
variable {seed : Lr_seed_d Z ω B S} {W W' : SharpSeedMeasuredWindow_m Z ω B S B}
variable {m : Nat} {r : Fin m → M.Domain} {rb : ∀ i, M.mem (r i) B}

/-- 蓝图相同便确定同一个参数图、位集和实数函数图，包括全部取零边。 -/
theorem agree_of_blueprint_l (left : SharpSeedMeasuredCharacteristicCode_d Z seed W D r rb p V o x)
    (right : SharpSeedMeasuredCharacteristicCode_d Z seed W' D' r rb p' V' o' x') (blueprint : D = D') :
    p = p' ∧ V = V' ∧ o = o' ∧ x = x' ∧ ∀ i y, Rd_entry_d i y x ↔ Rd_entry_d i y x' := by
  have parameters := left.measured.parameters.unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 right.measured.parameters
  subst D' p'
  have valueSet := Z.1.eq_of_same_members V V'
    (fun v => (left.measured.code v).trans (right.measured.code v).symm)
  have one := Structure.IsOrdinalOne.eq Z.1 left.measured.one right.measured.one
  obtain ⟨z, empty, char⟩ := left.characteristic
  obtain ⟨z', empty', char'⟩ := right.characteristic
  have zero := Z.1.eq_of_same_members z z'
    (fun a => ⟨fun mem => (empty a mem).elim, fun mem => (empty' a mem).elim⟩)
  have entries (i y : M.Domain) : Rd_entry_d i y x ↔ Rd_entry_d i y x' := by
    change M.PairMember (kp_pair_l (ZF.modelsKP Z)) i y x ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) i y x'
    rw [char.2 i y, char'.2 i y, valueSet, one, zero]
  have real := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := (kp_pair_l (ZF.modelsKP Z))) Z.1 char.1.1.1 char'.1.1.1 entries
  exact ⟨rfl, valueSet, one, real, entries⟩

/-- 实际初等包含及覆盖内部 ω 的共同枚举使全部蓝图任务和实数边一致。 -/
theorem compare_on_prefix_l (left : SharpSeedMeasuredCharacteristicCode_d Z seed W D r rb p V o x)
    (right : SharpSeedMeasuredCharacteristicCode_d Z seed W' D' r rb p' V' o' x')
    (blue : SharpSeedMeasuredBlueprint_d Z W D) (blue' : SharpSeedMeasuredBlueprint_d Z W' D')
    {δ C k E L C' k' E' L' : M.Domain}
    (short : SharpSeedMeasuredStage_d Z W δ C k E L)
    (short' : SharpSeedMeasuredStage_d Z W' δ C' k' E' L')
    (extension : SharpSeedMeasuredExtension_d Z W W' δ) (long : M.MemberSubset ω δ) :
    D = D' ∧ p = p' ∧ V = V' ∧ o = o' ∧ x = x' ∧ ∀ i y, Rd_entry_d i y x ↔ Rd_entry_d i y x' := by
  have blueprint := blue.compare_on_prefix_l Z blue' seed short short' extension long
  exact ⟨blueprint, left.agree_of_blueprint_l Z right blueprint⟩

/-- 同一原测度的两次实际窗口构造有同一个蓝图及同一个实数函数图。 -/
theorem compare_same_measure_l (left : SharpSeedMeasuredCharacteristicCode_d Z seed W D r rb p V o x)
    (right : SharpSeedMeasuredCharacteristicCode_d Z seed W' D' r rb p' V' o' x')
    (blue : SharpSeedMeasuredBlueprint_d Z W D) (blue' : SharpSeedMeasuredBlueprint_d Z W' D')
    (height : W.height = W'.height) (measure : W.measureSet = W'.measureSet)
    (long : M.MemberSubset ω W.height) :
    D = D' ∧ p = p' ∧ V = V' ∧ o = o' ∧ x = x' ∧ ∀ i y, Rd_entry_d i y x ↔ Rd_entry_d i y x' := by
  have blueprint := blue.compare_same_measure_l Z blue' seed height measure long
  exact ⟨blueprint, left.agree_of_blueprint_l Z right blueprint⟩

/-- 同一个码位通过两个实际短枚举和原逆坍塌图读取命名语言。 -/
theorem read_common_prefix_l (left : SharpSeedMeasuredCharacteristicCode_d Z seed W D r rb p V o x)
    (right : SharpSeedMeasuredCharacteristicCode_d Z seed W' D' r rb p' V' o' x')
    (blue : SharpSeedMeasuredBlueprint_d Z W D) (blue' : SharpSeedMeasuredBlueprint_d Z W' D')
    {δ C k E L C' k' E' L' : M.Domain}
    (a₀ : SharpSeedMeasuredStage_d Z W δ C k E L) (a₁ : SharpSeedMeasuredStage_d Z W' δ C' k' E' L')
    (extension : SharpSeedMeasuredExtension_d Z W W' δ) (long : M.MemberSubset ω δ)
    {n : Nat} (φ : LpExpandedFormula (n + m)) (closed : φ.FreeClosed) :
    ∃ v t, M.mem v ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t δ C ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t δ C' ∧
      ∀ (indices : Fin n → M.Domain), (∀ i, M.mem (indices i) δ) →
        (∀ i j, i < j → M.mem (indices i) (indices j)) →
        ∃ (a s : Fin n → M.Domain)
          (edges : ∀ i, Rd_entry_d (s i) (a i) k) (edges' : ∀ i, Rd_entry_d (s i) (a i) k'),
          (∀ i, Rd_entry_d (indices i) (s i) t) ∧
          (∀ i, Rd_entry_d (indices i) (a i) E ∧ Rd_entry_d (indices i) (a i) E' ∧
            Rd_entry_d (indices i) (a i) W.enumeration ∧ Rd_entry_d (indices i) (a i) W'.enumeration) ∧
          (∀ i, Rd_entry_d (s i) (a i) W.inverse ∧ Rd_entry_d (s i) (a i) W'.inverse) ∧
          let d₀ := a₀.stage.layer_l Z
          let d₁ := a₁.stage.layer_l Z
          let A := rt_model_l C d₀.source_nonempty
          let N₀ := rt_model_l W.target d₀.target_nonempty
          let N₁ := rt_model_l W'.target d₁.target_nonempty
          let bb₀ := d₀.seed_members B seed.2.2.1
          let bb₁ := d₁.seed_members B seed.2.2.1
          let bA := d₀.graph.input_mem_of_pairMember bb₀
          let b₀ := d₀.graph.output_mem_of_pairMember bb₀
          let b₁ := d₁.graph.output_mem_of_pairMember bb₁
          let η₀ := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := W.relation) W.source.1.2.1 a r B
            (fun i => d₀.graph.output_mem_of_pairMember (edges i))
            (fun i => d₀.target_transitive B b₀ (r i) (rb i)) b₀
          let η₁ := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := W'.relation) W'.source.1.2.1 a r B
            (fun i => d₁.graph.output_mem_of_pairMember (edges' i))
            (fun i => d₁.target_transitive B b₁ (r i) (rb i)) b₁
          let τ₀ : Env N₀ (n + m) := ⟨fun i => η₀.bound i.castSucc, fun _ => ⟨B, b₀⟩⟩
          let τ₁ : Env N₁ (n + m) := ⟨fun i => η₁.bound i.castSucc, fun _ => ⟨B, b₁⟩⟩
          let ρ : Env A (n + m) := ⟨
            Fin.addCases (fun i => ⟨s i, d₀.graph.input_mem_of_pairMember (edges i)⟩)
              (fun i => ⟨r i, d₀.source_transitive B bA (r i) (rb i)⟩), fun _ => ⟨B, bA⟩⟩
          (Rd_entry_d v o x ↔ lp_expanded_satisfies_l (fun y : A.Domain => M.mem y.val B) ρ φ) ∧
          (Rd_entry_d v o x ↔ lp_expanded_satisfies_l (fun y : N₀.Domain => M.mem y.val B) τ₀ φ) ∧
          (Rd_entry_d v o' x' ↔ lp_expanded_satisfies_l (fun y : N₁.Domain => M.mem y.val B) τ₁ φ) := by
  have agreement := left.compare_on_prefix_l Z right blue blue' a₀ a₁ extension long
  have valueSet := agreement.2.2.1
  obtain ⟨sourceEq, graphEq, enumEq, rangeEq⟩ := a₀.same_prefix_l Z a₁ seed.1.1 extension
  subst C' k' E' L'
  obtain ⟨T, s₀, t, bij, inc, sub, sub', cut, cut', sourceTuple, sourceTuple', pullback, pullback'⟩ :=
    a₀.common_internal_tuple_l Z a₁ seed.1.1 extension (n := δ) a₀.stage.limit.1 (fun _ hi => hi)
  obtain ⟨v, hv, read⟩ := left.measured.read φ closed
  refine ⟨v, t, hv, sourceTuple, sourceTuple', fun indices inside inc => ?_⟩
  obtain ⟨a, s, edges, names, full, target, source⟩ := read a₀ indices inside inc
  have coordinates i : Rd_entry_d (indices i) (s i) t :=
    (pullback (indices i) (s i)).mpr ⟨inside i, a i,
      (cut.2 (indices i) (a i)).mpr ⟨inside i, (names i).1⟩, edges i⟩
  have names' i := ((a₁.restrict.2 (indices i) (a i)).mp (names i).1).2
  have full' := a₁.stage.into_full_l Z seed.1.1
  refine ⟨a, s, edges, edges, coordinates, (fun i => ⟨(names i).1, (names i).1, (names i).2, names' i⟩),
    (fun i => ⟨full i, full' _ _ (edges i)⟩), source, target, ?_⟩
  have bit : Rd_entry_d v o x ↔ Rd_entry_d v o' x' := by
    rw [left.measured.bits v, right.measured.bits v, valueSet]
  have transfer := sharp_lr_layer_parameter_truth_l Z seed (a₁.stage.layer_l Z) W'.source
    r rb φ closed s a edges
  exact bit.symm.trans (source.trans transfer)

end SharpSeedMeasuredCharacteristicCode_d

/-- 同一原测度的两个实际窗口各自构造证书，并产出同一个实数函数图。 -/
theorem SharpSeedMeasuredBlueprint_d.named_code_same_measure_l
    {ω B S D D' : M.Domain} {W W' : SharpSeedMeasuredWindow_m Z ω B S B}
    (left : SharpSeedMeasuredBlueprint_d Z W D) (right : SharpSeedMeasuredBlueprint_d Z W' D')
    (seed : Lr_seed_d Z ω B S) (height : W.height = W'.height) (measure : W.measureSet = W'.measureSet)
    (long : M.MemberSubset ω W.height)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) :
    D = D' ∧ ∃ p V o x, SharpSeedMeasuredCharacteristicCode_d Z seed W D r rb p V o x ∧
      SharpSeedMeasuredCharacteristicCode_d Z seed W' D' r rb p V o x := by
  obtain ⟨p, V, o, x, code⟩ := W.named_real_characteristic_code_l Z seed left r rb
  obtain ⟨p', V', o', x', code'⟩ := W'.named_real_characteristic_code_l Z seed right r rb
  obtain ⟨blueprint, parameters, bits, one, graph, _⟩ :=
    code.compare_same_measure_l Z code' left right height measure long
  subst p' V' o' x'
  exact ⟨blueprint, p, V, o, x, code, code'⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
