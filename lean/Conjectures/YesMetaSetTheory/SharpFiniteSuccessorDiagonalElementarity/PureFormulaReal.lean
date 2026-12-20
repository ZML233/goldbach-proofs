import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable
import YesMetaZFC.Model.SetTheory.EM.Blueprint
import YesMetaZFC.Model.SetTheory.EM.InitialSegment

/-! # 不可分辨集的纯隶属公式实数

实数的成员是规范配对码 `(公式编号, 赋值长度)`。长度覆盖原程序的坐标，
真值由递增元组的实际有限赋值计算。补全赋值时可用任意合法支点，同一个
公式在有限图和完整图上的真值一致，因此支点不进入实数的定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Sharp_pure_bit_d / sharp_pure_bit_m (ω C R H v) in M using J, hE :=
  ⟪∃ a n l F r q, n ∈ ω ∧ Sc_num_d(ω,a,q) ∧ Oc_pair_d(q,n,v) ∧
    Sformula_d(ω,a,l,F,r) ∧ Sbound_d(F,n) ∧
    (∀ s, fn0_sat_l(n,H,s) → Formula.satisfies_isIncreasingOrdinalSequence_iff(s,n) →
      Sft_query_d(ω,C,R,a,s))⟫

noncomputable def Sharp_pure_real_d (J : kpair_convention_l.Interpretation M)
    (ω C R H D : M.Domain) : Prop :=
  ∀ v, M.mem v D ↔ M.mem v ω ∧ Sharp_pure_bit_d J ω C R H v

variable (Z : M.Models ZF)

private theoremₛ sharp_empty_function_l {zero B : M.Domain}
    (empty : ∀ x, ¬ M.mem x zero) : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) zero zero B := by
  have seq := Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP Z)) empty
  exact ⟨seq.2.1, seq.2.2, fun i hi => (empty i hi).elim⟩

/-- 空的基集参数列使拼接长度仍为 n。有限满足证书消去其余赋值坐标。 -/
private theoremₛ sharp_pure_finite_truth_l {ω c C R B u zero a l F r n s : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x zero)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C R) (hu : M.mem u C)
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n C) :
    Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω C R a s ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c C B u n a zero s := by
  have emp := Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP Z)) empty
  have restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨hs.1.1, fun i x =>
    ⟨fun ix => ⟨hs.input_mem_of_pairMember ix, ix⟩, And.right⟩⟩
  have tail : Fs_tail_d (kp_pair_l (ZF.modelsKP Z)) n zero s zero := ⟨emp.2.1.1, fun i x =>
    ⟨fun ix => (empty i ((emp.2.2 i).mpr ⟨x, ix⟩)).elim, fun h => (empty i h.1).elim⟩⟩
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) hs hu
  have sub : M.MemberSubset n ω := hw.transitive (ZF.modelsKP Z) n hn
  have agree : Senv_agree_d (kp_pair_l (ZF.modelsKP Z)) n s f :=
    senv_fill_agree_l (kp_pair_l (ZF.modelsKP Z)) sub restrict fill
  obtainₛ S, hS := ⟪n ⟶ C⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ E, hE := ⟪ω ⟶ C⟫ using (kp_pair_l (ZF.modelsKP Z))
  have finite := sft_query_l Z (R := R) ha hn bound hS ((hS s).mpr hs)
  have compare := ssat_spaces_l (kp_pair_l (ZF.modelsKP Z)) Z (R := R) ha.2.1 bound hS hE (fun _ h => h)
    sub ha.2.2 ((hS s).mpr hs) ((hE f).mpr ff) agree
  have sat := satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model ha hE (f := f)
  have add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) n n zero := (ZF.ordinalAddition_zero_iff Z (𝕀 := (kp_pair_l (ZF.modelsKP Z))) empty).mpr rfl
  have read := mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z (c := c) (a := a) hw (hw.empty_mem_l Z.1 empty)
    (sharp_empty_function_l Z (B := B) empty) hn add hs restrict tail fill
  exact finite.trans (compare.trans (sat.symm.trans read.symm))

private theoremₛ sharp_pure_indiscernible_l {ω c C R B u H a l F r n s t : M.Domain}
    (hw : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C R) (sub : M.MemberSubset H C) (hu : M.mem u C)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C B u H) (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n) (hs : Fn0_d n H s) (ht : Fn0_d n H t)
    (is : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n) (it : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t n) :
    Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω C R a s ↔ Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω C R a t := by
  obtain_dep ⟨zero, empty, zw⟩ := hw.1.1
  have p := fn0_of_function_l (ZF.modelsKP Z) (sharp_empty_function_l Z (B := B) empty)
  have readS := sharp_pure_finite_truth_l Z (B := B) hw empty model hu ha hn bound
    (fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub))
  have readT := sharp_pure_finite_truth_l Z (B := B) hw empty model hu ha hn bound
    (fn0_function_l (ZF.modelsKP Z) (ht.mono_target_l sub))
  exact readS.trans ((ind a l F r n zero zero s t ha hn zw p hs ht is it).trans readT.symm)

/-- 用背景分离构造实际自然数子集，不为公式选择真值见证。 -/
theoremₛ sharp_pure_real_exists_l (ω C R H : M.Domain) :
    ∃ D, Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H D := by
  obtainₛ D, spec := ⟪v ∈ ω | Sharp_pure_bit_d(ω,C,R,H,v)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨D, spec⟩

theoremₛ Sharp_pure_real_d.unique_l {ω C R H D E : M.Domain}
    (left : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H D) (right : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H E) : D = E :=
  Z.1.eq_of_same_members D E fun v => (left v).trans (right v).symm

/-- 一个实际递增元组读出实数的指定码位。规范编号和配对均可消去，
    因此从该码位取出的公式和长度正是输入的公式和长度。 -/
theoremₛ Sharp_pure_real_d.read_tuple_l {ω c C R B u H D a l F r n q v s : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H D) (hw : M.IsOmega ω)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C R) (sub : M.MemberSubset H C) (hu : M.mem u C)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C B u H) (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v)
    (hs : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n) :
    M.mem v D ↔ Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω C R a s := by
  constructor
  · intro hv
    obtain_dep ⟨a', n', l', F', r', q', _, num', pair', _, _, all⟩ := ((code v).mp hv).2
    obtain ⟨eqQ, eqN⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z pair pair'
    subst q'
    subst n'
    have eqA := sc_num_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw num num'
    subst a'
    exact all s hs inc
  · intro h
    have qω := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num
    refine (code v).mpr ⟨oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw qω hn pair,
      a, n, l, F, r, q, hn, num, pair, ha, bound, ?_⟩
    intro t ht it
    exact (sharp_pure_indiscernible_l Z hw model sub hu ind ha hn bound hs ht inc it).mp h

/-- 任何含一条实际 ω 长递增列的子集都读出同一个实数。 -/
theoremₛ Sharp_pure_real_d.window_l {ω c C R B u H D L e : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H D) (hw : M.IsOmega ω)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C R) (sub : M.MemberSubset H C) (hu : M.mem u C)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C B u H) (inside : M.MemberSubset L H)
    (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω L) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e ω) :
    Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R L D := by
  intro v
  refine (code v).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨a, n, l, F, r, q, hn, num, pair, ha, bound, all⟩
    exact ⟨a, n, l, F, r, q, hn, num, pair, ha, bound,
      fun s hs si => all s (hs.mono_target_l inside) si⟩
  · rintro ⟨a, n, l, F, r, q, hn, num, pair, ha, bound, all⟩
    obtain_dep ⟨P, s, _, PL, _, fs, si⟩ := bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.members_areOrdinals (ZF.modelsKP Z) n hn)
      (hw.transitive (ZF.modelsKP Z) n hn) enum inc
    have hs := (fn0_of_function_l (ZF.modelsKP Z) fs.1.1).mono_target_l PL
    refine ⟨a, n, l, F, r, q, hn, num, pair, ha, bound, ?_⟩
    intro t ht ti
    exact (sharp_pure_indiscernible_l Z hw model sub hu ind ha hn bound
      (hs.mono_target_l inside) ht si ti).mp (all s hs si)

/-- 每个合法公式都有内部自然数码及足够长的实际查询元组。 -/
theoremₛ Sharp_pure_real_d.read_prefix_l {ω c C R B u H D e a l F r : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H D) (hw : M.IsOmega ω)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C R) (sub : M.MemberSubset H C) (hu : M.mem u C)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C B u H)
    (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e ω)
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) :
    ∃ n q v s L, M.mem n ω ∧ Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v ∧ M.mem v ω ∧ Bp_initial_d (kp_pair_l (ZF.modelsKP Z)) e n L ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s e n ∧ Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n ∧
      (M.mem v D ↔ Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω C R a s) := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨n, hn, bound⟩ := sbound_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha.2.1
  obtain_dep ⟨q, num⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha
  have hq := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num
  obtain_dep ⟨v, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem hq) (ow.mem hn)
  obtain_dep ⟨L, s, initial, inside, restriction, bij, increasing⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem hn) (ow.transitive n hn) enum inc
  have hs := (fn0_of_function_l (ZF.modelsKP Z) bij.1.1).mono_target_l inside
  exact ⟨n,q,v,s,L,hn,bound,num,pair,oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw hq hn pair,
    initial,restriction,hs,increasing,
    code.read_tuple_l Z hw model sub hu ind ha hn bound num pair hs increasing⟩

/-- 纯实数中的一个码位与同一坐标集的原 EM 蓝图中的空参数任务一致。 -/
theoremₛ Sharp_pure_real_d.blueprint_bit_l {ω c C R B u H D J U zero j a l F r n q v s : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H D) (hw : M.IsOmega ω)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C R) (sub : M.MemberSubset H C) (hu : M.mem u C)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C B u H) (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n) (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n v)
    (hs : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c C B u H J U) (hj : M.mem j J)
    (task : Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j a n zero) (empty : ∀ x, ¬ M.mem x zero) : M.mem v D ↔ M.mem j U := by
  have finite := code.read_tuple_l Z hw model sub hu ind ha hn bound num pair hs inc
  have truth := sharp_pure_finite_truth_l Z (B := B) hw empty model hu ha hn bound
    (fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub))
  have read := bp.read_l (kp_pair_l (ZF.modelsKP Z)) ind hj task ha hn (hw.empty_mem_l Z.1 empty)
    (fn0_of_function_l (ZF.modelsKP Z) (sharp_empty_function_l Z (B := B) empty)) hs inc
  exact finite.trans (truth.trans read.symm)

end YesMetaZFC.SetTheory.InnerModel
