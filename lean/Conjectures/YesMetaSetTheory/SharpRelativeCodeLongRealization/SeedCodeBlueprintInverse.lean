import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode

/-! # 从原参数实数图恢复实际 EM 蓝图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Sharp_seed_task_bit_d / sharp_seed_task_bit_m (ω G j) in M using I :=
  ⟪∃ a n p q v U, mc_task_sat_l(j, a, n, p) ∧ Rd_entry_d(p, U, G) ∧
    Sc_num_d(ω, a, q) ∧ Oc_pair_d(q, n, v) ∧ v ∈ U⟫

/-- 原参数码图在指定的真实赋值上读出内部公式真值。 -/
def SharpSeedCodeReads_d (I : kpair_convention_l.Interpretation M)
    (ω c X B a H J G : M.Domain) : Prop :=
  ∀ j f n p q v U s, M.mem j J → Mc_task_d I j f n p →
    Sc_num_d I ω f q → Oc_pair_d I q n v → Rd_entry_d p U G →
    Fn0_d n H s → M.IsIncreasingOrdinalSequence I s n →
    (M.mem v U ↔ Mc_truth_d I ω c X B a n f p s)

variable (Z : M.Models ZF)

private theorem seed_code_task_bit_l {ω Q W G j f n p q v U : M.Domain}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G Q W)
    (task : Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j f n p) (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω f q)
    (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v) (entry : Rd_entry_d p U G) :
    Sharp_seed_task_bit_d (kp_pair_l (ZF.modelsKP Z)) ω G j ↔ M.mem v U := by
  constructor
  · rintro ⟨f', n', p', q', v', U', task', entry', num', pair', bit⟩
    obtain ⟨rfl, rfl, rfl⟩ := task.unique_l (kp_pair_l (ZF.modelsKP Z)) task'
    have eqU := graph.1.2 p U U' entry entry'
    have eqq := sc_num_unique_l (kp_pair_l (ZF.modelsKP Z)) Z num num'
    subst U' q'
    have eqv := oc_pair_unique_l (kp_pair_l (ZF.modelsKP Z)) Z pair pair'
    exact eqv.symm ▸ bit
  · intro bit
    exact ⟨f, n, p, q, v, U, task, entry, num, pair, bit⟩

/-- 在原内部任务池中按原参数图的实数位分离。直接由同一位的读法
    证明不可分辨性。实际枚举提供每个内部有限元数的赋值。 -/
theoremₛ sharp_seed_blueprint_of_code_graph_l
    {ω κ c X B a H J C Q S P T A F W G θ E : M.Domain}
    (hw : M.IsOmega ω)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B a C Q S P T J A F)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G Q W)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H J G)
    (cover : M.MemberSubset ω θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) :
    ∃ Δ, (∀ j, M.mem j Δ ↔ M.mem j J ∧ Sharp_seed_task_bit_d (kp_pair_l (ZF.modelsKP Z)) ω G j) ∧
      Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H J Δ ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H := by
  obtainₛ Δ, bits := ⟪j ∈ J | Sharp_seed_task_bit_d(ω, G, j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have tuple (n : M.Domain) (hn : M.mem n ω) :
      ∃ s, Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n := by
    have nθ := cover n hn
    have sub : M.MemberSubset n θ := inc.1.1.1.transitive n nθ
    obtainₛ s, hs := ⟪E ↾ n⟫ using (kp_pair_l (ZF.modelsKP Z))
    have source i x (ix : Rd_entry_d i x s) : Rd_entry_d i x E := ((hs.2 i x).mp ix).2
    exact ⟨s, fn0_of_function_l (ZF.modelsKP Z) (hs.isSetFunctionFromTo en sub),
      ⟨inc.1.1.restriction nθ hs, fun i hi x ix => inc.1.2 i (sub i hi) x (source i x ix)⟩,
      fun i hi j hj ij x y ix jy => inc.2 i (sub i hi) j (sub j hj) ij x y
        (source i x ix) (source j y jy)⟩
  have bitRead {j f n p l L r}
      (hj : M.mem j J) (task : Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j f n p) (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω f l L r)
      {s : M.Domain} (hs : Fn0_d n H s) (hi : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n) :
      Sharp_seed_task_bit_d (kp_pair_l (ZF.modelsKP Z)) ω G j ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a n f p s := by
    obtain ⟨q, num⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw form
    have bound := family.task_l Z hj task
    let oω := hw.isOrdinal (ZF.modelsKP Z)
    obtain ⟨v, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
      (oω.mem (sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num)) (oω.mem bound.2.1)
    obtain ⟨U, _, input⟩ := graph.2.2 p bound.2.2
    exact (seed_code_task_bit_l Z graph task num pair input).trans
      (read j f n p q v U s hj task num pair input hs hi)
  refine ⟨Δ, bits, ?_, ?_⟩
  · intro j
    refine (bits j).trans (and_congr_right fun hj => ⟨?_, ?_⟩)
    · intro yes
      have decoded := yes
      obtain ⟨f, n, p, _, _, _, task, _, _, _, _⟩ := decoded
      obtain ⟨l, L, r, form⟩ := (family.codes f).mp (family.task_l Z hj task).1
      exact ⟨f, n, p, task, fun _ hs hi => (bitRead hj task form hs hi).mp yes⟩
    · rintro ⟨f, n, p, task, all⟩
      obtain ⟨l, L, r, form⟩ := (family.codes f).mp (family.task_l Z hj task).1
      obtain ⟨s, hs, hi⟩ := tuple n (family.task_l Z hj task).2.1
      exact (bitRead hj task form hs hi).mpr (all s hs hi)
  · intro f l L r n m p s t form hn hm hp hs ht sInc tInc
    have param := (family.params p).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) hp⟩
    obtain ⟨j, hj, task, _⟩ := family.index_l Z ((family.codes f).mpr ⟨l, L, r, form⟩) hn param
    exact (bitRead hj task form hs sInc).symm.trans (bitRead hj task form ht tInc)

/-- 每个码位都来自原任务池时，解码后逐位得到同一个实数图。 -/
theorem sharp_seed_recovered_code_l
    {ω κ c X B a J C Q S P T A F W G Δ p U : M.Domain}
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B a C Q S P T J A F)
    (power : M.IsPowerSetOf W ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G Q W)
    (bits : ∀ j, M.mem j Δ ↔ M.mem j J ∧ Sharp_seed_task_bit_d (kp_pair_l (ZF.modelsKP Z)) ω G j)
    (entry : Rd_entry_d p U G)
    (shape : ∀ v, M.mem v U →
      ∃ j f n q, M.mem j J ∧ Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j f n p ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω f q ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v) :
    Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω Δ p U := by
  intro v
  constructor
  · intro hv
    obtain ⟨j, f, n, q, hj, task, num, pair⟩ := shape v hv
    exact ⟨(power U).mp (graph.output_mem_of_pairMember entry) v hv,
      f, n, q, j, (family.task_l Z hj task).2.1, num, pair,
      (bits j).mpr ⟨hj, (seed_code_task_bit_l Z graph task num pair entry).mpr hv⟩, task⟩
  · rintro ⟨_, f, n, q, j, _, num, pair, hj, task⟩
    exact (seed_code_task_bit_l Z graph task num pair entry).mp ((bits j).mp hj).2

end YesMetaZFC.SetTheory.InnerModel
