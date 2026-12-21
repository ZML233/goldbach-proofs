import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeEMBlueprint
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.NamedPredicate

/-! # 有实际命名集合的相对锐锋实数码

在背景模型的自然数中分离公式编号与元组长度的配对码。源结构的真值用
空附加参数图和命名集合补全。每个编译码可在任一同长的递增不可分辨元组
上查询，并可在固定命名集合的初等自嵌入后的赋值上读回。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Sharp_relative_bit_d / sharp_relative_bit_m (ω c X B a H zero v) in M using J, hE :=
  ⟪∃ q n l F r i, n ∈ ω ∧ Sc_num_d(ω,q,i) ∧ Oc_pair_d(i,n,v) ∧
    Sformula_d(ω,q,l,F,r) ∧
    (∀ s, fn0_sat_l(n,H,s) → Formula.satisfies_isIncreasingOrdinalSequence_iff(s,n) →
      Mc_truth_d(ω,c,X,B,a,n,q,zero,s))⟫

def Sharp_relative_real_d (J : kpair_convention_l.Interpretation M)
    (ω c X B a H zero D : M.Domain) : Prop :=
  ∀ v, M.mem v D ↔ M.mem v ω ∧ Sharp_relative_bit_d J ω c X B a H zero v

variable (Z : M.Models ZF)

/-- 背景模型用分离构造实际自然数子集。 -/
theoremₛ sharp_relative_real_exists_l (ω c X B a H zero : M.Domain) :
    ∃ D, Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H zero D := by
  obtainₛ D, spec := ⟪v ∈ ω | Sharp_relative_bit_d(ω,c,X,B,a,H,zero,v)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨D, spec⟩

/-- 每个实际递增元组都能读出同一位的真值。 -/
theoremₛ Sharp_relative_real_d.read_tuple_l {ω c X B a H zero D q l F r n i v s : M.Domain}
    (code : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H zero D) (hw : M.IsOmega ω)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H) (hq : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r)
    (hn : M.mem n ω) (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q i) (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) i n v)
    (empty : ∀ x, ¬ M.mem x zero) (hs : Fn0_d n H s)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n) :
    M.mem v D ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a n q zero s := by
  constructor
  · intro hv
    obtain_dep ⟨q', n', l', F', r', i', _, num', pair', _, all⟩ := ((code v).mp hv).2
    obtain ⟨eqI, eqN⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z pair pair'
    subst i'
    subst n'
    have eqQ := sc_num_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw num num'
    subst q'
    exact all s hs inc
  · intro truth
    have iω := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num
    refine (code v).mpr ⟨oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw iω hn pair,
      q, n, l, F, r, i, hn, num, pair, hq, ?_⟩
    intro t ht it
    have seq := Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP Z)) empty
    have graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) zero zero B :=
      ⟨seq.2.1, seq.2.2, fun j hj => (empty j hj).elim⟩
    exact (ind q l F r n zero zero s t hq hn (hw.empty_mem_l Z.1 empty)
      (fn0_of_function_l (ZF.modelsKP Z) graph) hs ht inc it).mp truth

/-- 源公式只编译一次，所得码位统一读取全部实际递增元组。 -/
theoremₛ Sharp_relative_real_d.read_expanded_l
    {ω κ c X R B a H zero D : M.Domain}
    (code : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H zero D) (hw : M.IsOmega ω)
    (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H)
    (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    (empty : ∀ x, ¬ M.mem x zero) {nx : Nonempty {x // M.mem x X}} (ha : M.mem a X)
    (ext : Extensional (rt_model_l X nx))
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r i v, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q i ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) i len v ∧ M.mem v ω ∧
      ∀ (g : Fin n → (rt_model_l X nx).Domain), (∀ j, M.mem (g j).val H) →
        (∀ j k, j < k → M.mem (g j).val (g k).val) →
        (M.mem v D ↔ lp_expanded_satisfies_l
          (fun x : (rt_model_l X nx).Domain => M.mem x.val a)
          ⟨g, fun _ => ⟨a, ha⟩⟩ p) := by
  let N := rt_model_l X nx
  let named : N.Domain := ⟨a, ha⟩
  let nameTerm : Term (n + 1) := .bound (Fin.last n)
  let coordTerm (j : Fin n) : Term (n + 1) := .bound j.castSucc
  let φ := sharp_named_formula_m p nameTerm coordTerm
  have cφ : φ.FreeClosed := sharp_named_formula_closed_l p closed nameTerm coordTerm rfl (fun _ => rfl)
  obtain ⟨q, l, F, r, hq, decode⟩ :=
    pr_source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z (n := n) (m := 0) hw source.1 φ cφ hBX ha
  obtain ⟨len, hlen⟩ := num_exists_l (ZF.modelsKP Z) n
  have lenω := num_mem_l Z.1 hw hlen
  obtain_dep ⟨i, num⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hq
  have iω := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨v, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (oω.mem iω) (oω.mem lenω)
  let params : Fin 0 → M.Domain := Fin.elim0
  have noParams : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) params zero := by
    refine ⟨fun x hx => (empty x hx).elim, fun j x => ⟨?_, ?_⟩⟩
    · rintro ⟨w, _, hw⟩
      exact (empty w hw).elim
    · rintro ⟨j, _, _⟩
      exact Fin.elim0 j
  refine ⟨len, q, l, F, r, i, v, hlen, hq, num, pair,
    oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw iω lenω pair, ?_⟩
  intro g inH inc
  let coords (j : Fin n) := (g j).val
  have inX (j : Fin n) : M.mem (coords j) X := (g j).property
  have inB (j : Fin 0) : M.mem (params j) B := Fin.elim0 j
  obtain ⟨len', s, hlen', seq, _, grows⟩ := wt_increasing_sequence_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hw ord coords
    (fun j => hHκ _ (inH j)) inc
  have eq := num_unique_l Z.1 hlen' hlen
  subst len'
  have hs := fn0_of_function_l (ZF.modelsKP Z) (seq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hlen inH)
  have bit := code.read_tuple_l Z hw ind hq lenω num pair empty hs grows
  have decoded := decode coords params len zero s hlen seq noParams inX inB
  let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 coords params a inX (fun j => hBX _ (inB j)) ha
  let ηN : Env N (n + 1) := ⟨η.bound, η.free⟩
  let ρ : Env N n := ⟨g, fun _ => named⟩
  have nameReads : nameTerm.eval ηN = named := by
    apply Subtype.ext
    change Pr_values_l coords params a (Fin.last n) = a
    exact Fin.lastCases_last
  have coordsRead (j : Fin n) : (coordTerm j).eval ηN = ρ.bound j := by
    apply Subtype.ext
    change Pr_values_l coords params a j.castSucc = coords j
    simp only [Pr_values_l, Fin.lastCases_castSucc]
    exact Fin.addCases_left (m := n) (n := 0) (motive := fun _ => M.Domain)
      (left := coords) (right := params) j
  have read := sharp_named_formula_sat_l ext p closed named nameTerm coordTerm ηN ρ nameReads coordsRead
  exact bit.trans (decoded.trans ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source nx φ ηN).symm.trans read))

/-- 固定命名集合的自嵌入把同一实际码位读到移位后的参数赋值。 -/
theoremₛ sharp_relative_real_shift_read_l
    {ω κ c X R B a H zero : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H)
    (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    (empty : ∀ x, ¬ M.mem x zero) {nx : Nonempty {x // M.mem x X}} (ha : M.mem a X)
    (ext : Extensional (rt_model_l X nx))
    (j : (rt_model_l X nx).Domain → (rt_model_l X nx).Domain)
    (elem : Pe_d (M := rt_model_l X nx) (N := rt_model_l X nx) j)
    (fixed : j ⟨a, ha⟩ = ⟨a, ha⟩) :
    ∃ D, Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H zero D ∧
      ∀ {n : Nat} (p : LpExpandedFormula n), p.FreeClosed →
        ∃ v, M.mem v ω ∧ ∀ (g : Fin n → (rt_model_l X nx).Domain),
          (∀ i, M.mem (g i).val H) → (∀ i k, i < k → M.mem (g i).val (g k).val) →
          let pred (x : (rt_model_l X nx).Domain) := M.mem x.val a
          let ρ : Env (rt_model_l X nx) n := ⟨g, fun _ => ⟨a, ha⟩⟩
          (M.mem v D ↔ lp_expanded_satisfies_l pred ρ p) ∧
          (M.mem v D ↔ lp_expanded_satisfies_l pred (image_env_l j ρ) p) := by
  obtain ⟨D, code⟩ := sharp_relative_real_exists_l Z ω c X B a H zero
  refine ⟨D, code, ?_⟩
  intro n p closed
  obtain ⟨_, _, _, _, _, _, v, _, _, _, _, hvω, query⟩ :=
    code.read_expanded_l Z hw ord source ind hBX hHκ empty ha ext p closed
  refine ⟨v, hvω, ?_⟩
  intro g inH inc
  let N := rt_model_l X nx
  let named : N.Domain := ⟨a, ha⟩
  let ρ : Env N n := ⟨g, fun _ => named⟩
  let t : Term (n + 1) := .newest
  let w (i : Fin n) : Term (n + 1) := .bound i.succ
  let q := sharp_named_formula_m p t w
  have cq : q.FreeClosed := sharp_named_formula_closed_l p closed t w rfl (fun _ => rfl)
  have before := sharp_named_formula_sat_l ext p closed named t w (ρ.push named) ρ rfl (fun _ => rfl)
  have after := sharp_named_formula_sat_l ext p closed named t w (image_env_l j (ρ.push named))
    (image_env_l j ρ) fixed (fun _ => rfl)
  have read := query g inH inc
  exact ⟨read, read.trans (before.symm.trans ((elem q cq (ρ.push named)).trans after))⟩

end YesMetaZFC.SetTheory.InnerModel
