import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalMeasureReal
import YesMetaZFC.SetTheory.DependentChoice
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CanonicalCriticalReal

/-! # 正规对角轨道的内部序列与查询码

有限实参数置于序列的固定前缀。轨道整体平移时前缀保持不变。
实际内部图上的统一满足公式通过一次分离给出局部查询实数的全部成员。
全 L(ℝ) 的无界读回另需该截段的查询反射证明。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

/-- 闭合秩窗中的实际图可直接迭代，标准自然数码逐项读出同一轨道。 -/
theoremₛ sharp_lr_internal_orbit_graph_l {ω A F : M.Domain}
    (hw : M.IsOmega ω) (hF : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) F A A)
    {κ : M.Domain} (hκA : M.mem κ A)
    (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (start : (s 0).val = κ)
    (edge : ∀ n, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (s n).val (s (n + 1)).val F) :
    ∃ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) g ω A ∧
      (∀ z, (∀ x, ¬ M.mem x z) → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) z κ g) ∧
      ∀ n a, Num_d n a → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) a (s n).val g := by
  obtain ⟨g, gfn, zero, step⟩ := ZFC.iterate_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw hF hκA
  refine ⟨g, gfn, zero, ?_⟩
  intro n
  induction n with
  | zero =>
    intro a na
    simpa only [start] using zero a na
  | succ n ih =>
    intro a na
    obtain ⟨x, _, hx⟩ := gfn.2.2 a (num_mem_l (ZFC.models_zf_l hZFC).1 hw na)
    obtain ⟨p, np, succ⟩ := na
    have hit := ih p np
    have next := step p a (s n).val x succ hit hx
    have eq := hF.1.2 (s n).val x (s (n + 1)).val next (edge n)
    rw [← eq]
    exact hx

/-- 参数占据初始有限坐标，其后的坐标逐项读取原轨道。 -/
def sharp_lr_parameter_sequence_l {α : Type u} :
    List α → (Nat → α) → Nat → α :=
  fun r s => r.foldr (fun x tail n =>
    match n with
    | .zero => x
    | .succ k => tail k) s

/-- 前缀与轨道一起沿同一个点值映射运输。 -/
theorem sharp_lr_parameter_map_l {α β : Type u} (f : α → β)
    (r : List α) (s : Nat → α) (n : Nat) :
    f (sharp_lr_parameter_sequence_l r s n) =
      sharp_lr_parameter_sequence_l (r.map f) (fun k => f (s k)) n := by
  induction r generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

/-- 在内部 ω 图前插入一个实际参数，仍保留整个对象自然数域。 -/
private theorem sharp_lr_prepend_graph_l {ω X G : M.Domain} (hw : M.IsOmega ω)
    (a : M.Domain) (ha : M.mem a X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G ω X) :
    ∃ H, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) H ω X ∧
      (∀ z, Num_d 0 z → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) z a H) ∧
      ∀ i j x, M.SuccessorOf j i → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) i x G → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) j x H := by
  obtain ⟨z, hz⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) 0
  obtainₛ H, fn, read := ⟪j ∈ ω ↦ x ∈ X |
    (j = z ∧ x = a) ∨ ∃ i, ⟨i, x⟩[_] ∈ G ∧ Formula.satisfies_isSuccessor_iff(j, i)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
  case total =>
    intro j hj
    classical
    by_cases empty : ∀ x, ¬ M.mem x j
    · exact ⟨a, Or.inl ⟨num_unique_l (ZFC.models_zf_l hZFC).1 (k := 0) empty hz, rfl⟩⟩
    · have nonempty : ∃ x, M.mem x j :=
        Classical.byContradiction (fun absent => empty (fun x hx => absent ⟨x, hx⟩))
      obtain ⟨i, hi, succ⟩ := hw.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l hZFC) hj nonempty
      obtain ⟨x, _, edge⟩ := graph.2.2 i hi
      exact ⟨x, Or.inr ⟨i, edge, succ⟩⟩
  case unique =>
    intro j _ x y hx hy
    rcases hx with ⟨eq, rfl⟩ | ⟨i, edge, succ⟩ <;>
      rcases hy with ⟨eq', rfl⟩ | ⟨i', edge', succ'⟩
    · rfl
    · exact (hz i' (eq ▸ succ'.predecessor_mem)).elim
    · exact (hz i (eq' ▸ succ.predecessor_mem)).elim
    · have same := Structure.SuccessorOf.predecessor_eq (ZFC.models_zf_l hZFC).1
        ((hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l hZFC))).mem (graph.input_mem_of_pairMember edge)) succ succ'
      exact graph.1.2 i x y edge (same.symm ▸ edge')
  case bound =>
    exact fun j x _ hx => hx.elim (fun h => h.2.symm ▸ ha)
      (fun ⟨_, edge, _⟩ => graph.output_mem_of_pairMember edge)
  refine ⟨H, fn, ?_, ?_⟩
  · intro b hb
    exact (read b a).mpr ⟨num_mem_l (ZFC.models_zf_l hZFC).1 hw hb, Or.inl ⟨num_unique_l (ZFC.models_zf_l hZFC).1 hb hz, rfl⟩⟩
  · intro i j x succ edge
    have iw := graph.input_mem_of_pairMember edge
    obtain ⟨j', succ', jw⟩ := hw.1.2 i iw
    have same := Structure.SuccessorOf.eq (ZFC.models_zf_l hZFC).1 succ' succ
    exact (read j x).mpr ⟨same ▸ jw, Or.inr ⟨i, edge, succ⟩⟩

/-- 有限参数前缀由实际内部图实现，标准坐标的读回同时覆盖前缀及轨道。 -/
theoremₛ sharp_lr_parameter_graph_l {ω X G : M.Domain} (hw : M.IsOmega ω)
    {ne : Nonempty {x : M.Domain // M.mem x X}}
    (t : Nat → (rt_model_l X ne).Domain)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G ω X)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (t n).val G)
    (r : List (rt_model_l X ne).Domain) :
    ∃ H, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) H ω X ∧
      ∀ n a, Num_d n a → Rd_entry_d a (sharp_lr_parameter_sequence_l r t n).val H := by
  induction r with
  | nil => exact ⟨G, graph, orbit⟩
  | cons x xs ih =>
    obtain ⟨J, jfn, rows⟩ := ih
    obtain ⟨H, hfn, first, step⟩ := sharp_lr_prepend_graph_l hZFC hw x.val x.property jfn
    refine ⟨H, hfn, fun n a na => ?_⟩
    cases n with
    | zero => exact first a na
    | succ n =>
      obtain ⟨p, np, succ⟩ := na
      exact step p a (sharp_lr_parameter_sequence_l xs t n).val succ (rows n p np)

private theorem sharp_lr_parameter_image_l
    {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (fixed : ∀ x, x ∈ r → e x = x) (s t : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (next : ∀ n, e (s n) = t n) (n : Nat) :
    e (sharp_lr_parameter_sequence_l r s n) = sharp_lr_parameter_sequence_l r t n := by
  revert fixed
  induction r generalizing n with
  | nil =>
    intro fixed
    exact next n
  | cons x xs ih =>
    intro fixed
    cases n with
    | zero => exact fixed x (List.mem_cons_self ..)
    | succ n => exact ih n (fun y hy => fixed y (List.mem_cons_of_mem x hy))

/-- 同一初等图同步平移轨道坐标，查询中的固定实参数始终占用原前缀。 -/
theoremₛ sharp_lr_fixed_parameter_truth_l
    {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e)
    (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (next : ∀ n, s (n + 1) = e (s n))
    (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (fixed : ∀ x, x ∈ r → e x = x)
    (q : HodCriticalQuery) (k d : Nat) :
    q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l r (fun n => s (n + k))) 0 ↔
      q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l r (fun n => s (n + (k + d)))) 0 := by
  let t (k : Nat) := sharp_lr_parameter_sequence_l r (fun n => s (n + k))
  have step (k : Nat) : q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (t k) 0 ↔ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (t (k + 1)) 0 := by
    let ρ : Env (lr_model_l (ZFC.models_zf_l hZFC)) q.indices.length := ⟨fun i => t k (q.indices.get i + 0), fun _ => t k 0⟩
    have same : (image_env_l e ρ).bound =
        (⟨fun i => t (k + 1) (q.indices.get i + 0), fun _ => t (k + 1) 0⟩ : Env (lr_model_l (ZFC.models_zf_l hZFC)) q.indices.length).bound := by
      funext i
      exact sharp_lr_parameter_image_l hZFC r fixed _ _
        (fun n => by simpa only [Nat.add_assoc] using (next (n + k)).symm) _
    exact (elem q.formula q.closed ρ).trans (Formula.closed_env_l q.formula q.closed same)
  change q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (t k) 0 ↔ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (t (k + d)) 0
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    exact ih.trans (by simpa only [Nat.add_assoc] using step (k + d))

/-- 全 L(ℝ) 中的实际轨道查询码。 -/
structure SharpLRDiagonalOrbitCode_d (ω : M.Domain) (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (D : M.Domain) : Prop where
  members : ∀ b, M.mem b D ↔
    ∃ q : HodCriticalQuery, HodCriticalDecodedCode_d (ZFC.models_zf_l hZFC) ω q b ∧ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) s 0

/-- 同一满足公式的一次分离给出局部查询实数及其全部可解码成员。 -/
theoremₛ sharp_lr_local_orbit_code_l {ω X G : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (tr : M.TransitiveSet X)
    {ne : Nonempty {x : M.Domain // M.mem x X}}
    (t : Nat → (rt_model_l X ne).Domain)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G ω X)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (t n).val G) :
    ∃ D, M.MemberSubset D ω ∧
      (∀ q b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b → (M.mem b D ↔ q.truth (H := rt_model_l X ne) t 0)) ∧
      ∀ b, M.mem b D ↔ ∃ q : HodCriticalQuery, HodCriticalDecodedCode_d (ZFC.models_zf_l hZFC) ω q b ∧ q.truth (H := rt_model_l X ne) t 0 := by
  obtain_dep ⟨c, relGraph, mdl, member⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) (X := X) (ne.elim fun x => ⟨x.val, x.property⟩)
  have source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c X relGraph := ⟨mdl, member⟩
  obtainₛ D, spec := ⟪b ∈ ω | Sc_sat_d(ω, c, b, G)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
  refine ⟨D, fun b hb => ((spec b).mp hb).1, ?_, ?_⟩
  · intro q b code
    exact (spec b).trans ((and_iff_right (HodCriticalNativeCode_d.mem_l (ZFC.models_zf_l hZFC) hw code)).trans
      (sharp4HOD_local_bit_l (ZFC.models_zf_l hZFC) hw t graph orbit source q code))
  · intro b
    constructor
    · intro hb
      have sat := ((spec b).mp hb).2
      obtain ⟨a, ha⟩ : ∃ a, Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω a b := by
        obtain ⟨a, ha, _⟩ := sat
        exact ⟨a, ha⟩
      obtain ⟨q, code⟩ := HodCriticalDecodedCode_d.of_decode_l (ZFC.models_zf_l hZFC) hw wf ha
      exact ⟨q, code, (code.2 tr t graph orbit source).mp sat⟩
    · rintro ⟨q, code, truth⟩
      obtain ⟨a, ha⟩ := code.1
      exact (spec b).mpr ⟨sc_num_natural_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hw ha,
        (code.2 tr t graph orbit source).mpr truth⟩

/-- 对全部查询给出反射证明时，原分离实数的全部成员在全 L(ℝ) 中读回。 -/
theoremₛ sharp_lr_orbit_code_read_l {ω D : M.Domain}
    {X : Structure.{u}} (t : Nat → X.Domain) (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (localCode : ∀ b, M.mem b D ↔
      ∃ q : HodCriticalQuery, HodCriticalDecodedCode_d (ZFC.models_zf_l hZFC) ω q b ∧ q.truth (H := X) t 0)
    (reflect : ∀ q : HodCriticalQuery, q.truth (H := X) t 0 ↔ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) s 0) :
    SharpLRDiagonalOrbitCode_d hZFC ω s D := by
  constructor
  intro b
  refine (localCode b).trans ?_
  constructor
  · rintro ⟨q, code, truth⟩
    exact ⟨q, code, (reflect q).mp truth⟩
  · rintro ⟨q, code, truth⟩
    exact ⟨q, code, (reflect q).mpr truth⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
