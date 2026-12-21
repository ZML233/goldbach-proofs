import YesMetaZFC.Model.SetTheory.EM.Blueprint
import YesMetaZFC.Model.SetTheory.EM.FiniteSupport
import YesMetaZFC.Model.SetTheory.EM.ParameterReading
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode

/-! # 命名种子 EM 蓝图的内部自然数码

固定有限基集参数图后，将该图对应的全部蓝图任务写入一个内部自然数子集。
每一位记录原公式自然数码与不可分辨元数的配对。参数图仍是原任务的第三个分量。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Sharp_seed_bit_d / sharp_seed_bit_m (ω D p v) in M using I :=
  ⟪∃ a n q j, n ∈ ω ∧ Sc_num_d(ω, a, q) ∧ Oc_pair_d(q, n, v) ∧
    j ∈ D ∧ mc_task_sat_l(j, a, n, p)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Sharp_seed_code_d / sharp_seed_code_m (ω D p U) in M using I :=
  ⟪∀ v, v ∈ U ↔ v ∈ ω ∧ Sharp_seed_bit_d(ω, D, p, v)⟫

variable (Z : M.Models ZF)

theoremₛ sharp_seed_code_exists_l (ω D p : M.Domain) : ∃ U, Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U := by
  obtainₛ U, read := ⟪v ∈ ω | Sharp_seed_bit_d(ω, D, p, v)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨U, read⟩

private theoremₛ sharp_seed_code_graph_l (ω D Q : M.Domain) :
    ∃ P G, M.IsPowerSetOf P ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G Q P ∧
      ∀ p U, Rd_entry_d p U G ↔ M.mem p Q ∧ Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U := by
  obtainₛ P, power := ⟪𝒫(ω)⟫
  obtainₛ G, gf, read := ⟪p ∈ Q ↦ U ∈ P | Sharp_seed_code_d(ω, D, p, U)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total => exact fun p _ => sharp_seed_code_exists_l Z ω D p
  case unique =>
    intro p _ U V hu hv
    exact Z.1.eq_of_same_members U V (fun x => (hu x).trans (hv x).symm)
  case bound =>
    exact fun p U _ hu => (power U).mpr (fun x hx => ((hu x).mp hx).1)
  exact ⟨P, G, power, gf, read⟩

/-- 位码的自然数配对和公式码都可解出，任务再由原参数图唯一确定。 -/
theoremₛ Sharp_seed_code_d.read_task_l {ω D p U a n q v j : M.Domain}
    (read : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U) (hw : M.IsOmega ω) (nω : M.mem n ω)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (bit : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v) (task : Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j a n p) :
    M.mem v U ↔ M.mem j D := by
  constructor
  · intro hv
    obtain_dep ⟨a', n', q', j', _, num', bit', active, task'⟩ := ((read v).mp hv).2
    obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z bit bit'
    have ea : a = a' := sc_num_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw num num'
    subst a'
    obtain ⟨t, ht, hj⟩ := task
    obtain ⟨t', ht', hj'⟩ := task'
    have et : t = t' := (kp_pair_l (ZF.modelsKP Z)).unique ht ht'
    subst t'
    have ej : j = j' := (kp_pair_l (ZF.modelsKP Z)).unique hj hj'
    exact ej.symm ▸ active
  · intro active
    exact (read v).mpr ⟨oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw (sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num) nω bit,
      a, n, q, j, nω, num, bit, active, task⟩

/-- 在实际有限参数域上收集这些自然数子集，并逐任务恢复原蓝图。 -/
theoremₛ sharp_seed_code_family_l {ω κ c X B u C Q S P T J A F D : M.Domain}
    (hw : M.IsOmega ω)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B u C Q S P T J A F)
    (sub : M.MemberSubset D J) :
    ∃ W G, M.IsPowerSetOf W ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G Q W ∧
      (∀ p U, Rd_entry_d p U G ↔ M.mem p Q ∧ Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U) ∧
      ∀ j, M.mem j D ↔ M.mem j J ∧
        ∃ a n p q v U, Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j a n p ∧ Rd_entry_d p U G ∧
          Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v ∧ M.mem v U := by
  obtain_dep ⟨W, G, power, gf, codes⟩ := sharp_seed_code_graph_l Z ω D Q
  refine ⟨W, G, power, gf, codes, fun j => ⟨?_, ?_⟩⟩
  · intro active
    have hj := sub j active
    obtain_dep ⟨t, ht, p, hp, tj⟩ := (family.domain j).mp hj
    obtain_dep ⟨a, ha, n, hn, ta⟩ := (family.labels t).mp ht
    have task : Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j a n p := ⟨t, ta, tj⟩
    obtain_dep ⟨l, R, r, form⟩ := (family.codes a).mp ha
    obtain ⟨q, num⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw form
    let ow := hw.isOrdinal (ZF.modelsKP Z)
    obtain_dep ⟨v, bit⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem (sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num)) (ow.mem hn)
    obtain_dep ⟨U, _, edge⟩ := gf.2.2 p hp
    have read := ((codes p U).mp edge).2
    exact ⟨hj, a, n, p, q, v, U, task, edge, num, bit, (read.read_task_l Z hw hn num bit task).mpr active⟩
  · rintro ⟨hj, a, n, p, q, v, U, task, edge, num, bit, yes⟩
    have hn := (family.task_l Z hj task).2.1
    have read := ((codes p U).mp edge).2
    exact (read.read_task_l Z hw hn num bit task).mp yes

/-- 同一个码位统一读取原传递载体上所有等长递增元组的真值。
    编译环境的最后一槽是实际命名集合，其余槽来自序数及给定参数图。 -/
theoremₛ Sharp_seed_code_d.read_formula_l
    {ω κ c X R B u H J D C Q S P T A F p U : M.Domain}
    (code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p U)
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hHκ : M.MemberSubset H κ) (hHX : M.MemberSubset H X)
    (hBX : M.MemberSubset B X) (hux : M.mem u X)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B u C Q S P T J A F)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H J D)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    {n m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) (pr : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p)
    (φ : Formula 1 (n + m + 1)) (closed : φ.FreeClosed)
    (nx : Nonempty {x // M.mem x X}) :
    ∃ v, M.mem v ω ∧ ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) H),
      (∀ i j, i < j → M.mem (a i) (a j)) →
      let η := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 a r u
        (fun i => hHX (a i) (ha i)) (fun i => hBX (r i) (rb i)) hux
      let ρ : Env (rt_model_l X nx) (n + m + 1) := ⟨η.bound, η.free⟩
      (M.mem v U ↔ Formula.satisfies ρ φ) := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨f, l, G, e, form, decode⟩ :=
    pr_source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z (n := n) (m := m) hw source.1 φ closed hBX hux
  obtain ⟨len, hlen⟩ := num_exists_l K n
  obtain ⟨k, hk⟩ := num_exists_l K m
  have lenω := num_mem_l Z.1 hw hlen
  have kω := num_mem_l Z.1 hw hk
  have finite := pr.function_l (kp_pair_l (ZF.modelsKP Z)) K hk rb
  obtain_dep ⟨j, hj, task, _⟩ := family.index_l Z ((family.codes f).mpr ⟨l, G, e, form⟩)
    lenω ((family.params p).mpr ⟨k, kω, finite⟩)
  obtain ⟨q, num⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw form
  have qω := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num
  let ow := hw.isOrdinal K
  obtain_dep ⟨v, bit⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem qω) (ow.mem lenω)
  have lookup := code.read_task_l Z hw lenω num bit task
  refine ⟨v, oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw qω lenω bit, fun a ha inc => ?_⟩
  obtain_dep ⟨l', s, hl', hs, _, increasing⟩ :=
    wt_increasing_sequence_l (kp_pair_l (ZF.modelsKP Z)) K hw ord a (fun i => hHκ (a i) (ha i)) inc
  have same : l' = len := num_unique_l Z.1 hl' hlen
  subst l'
  have intoH := hs.function_l (kp_pair_l (ZF.modelsKP Z)) K hlen ha
  have truth := bp.read_l (kp_pair_l (ZF.modelsKP Z)) ind hj task form lenω kω
    (fn0_of_function_l K finite) (fn0_of_function_l K intoH) increasing
  have read := decode a r len p s hlen hs pr (fun i => hHX (a i) (ha i)) rb
  let η := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 a r u
    (fun i => hHX (a i) (ha i)) (fun i => hBX (r i) (rb i)) hux
  let ρ : Env (rt_model_l X nx) (n + m + 1) := ⟨η.bound, η.free⟩
  have model : Formula.satisfies ρ φ ↔ Formula.satisfies η φ := smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source nx φ ρ
  exact lookup.trans (truth.trans (read.trans model.symm))

end YesMetaZFC.SetTheory.InnerModel
