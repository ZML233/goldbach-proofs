import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryMeasure

/-! # Neeman 4.6 的 Prikry 条件与同茎交

节点是模型内部的有限函数图。每个实际后继集在其节点的容许代数内测量。
两个同茎条件的交给出同一茎的共同加强，其后继集逐点等于左右后继集的交。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate PrikrySucc_d / prikry_succ_m (ω T s A) in M using I :=
  ⟪∀ x, x ∈ A ↔ ∃ t ∈ T, fseq_end_sat_l(ω, t, s, x)⟫

set_predicate PrikryStemTree_d / prikry_stem_tree_m (F T c C) in M :=
  ⟪Tree_d(F, C) ∧ C ⊆ T ∧ c ∈ C ∧ ∀ s ∈ C, c ⊆ s ∨ s ⊆ c⟫

set_predicate PrikryCondition_d / prikry_condition_m (ω F T G c C) in M using I :=
  ⟪PrikryStemTree_d(F, T, c, C) ∧ ∀ s ∈ C, c ⊆ s →
    ∃ U A, Formula.satisfies_orderedPairMem_iff(s, U, G) ∧ PrikrySucc_d(ω, C, s, A) ∧ A ∈ U⟫

/-- 两张实际图分别记录节点的容许代数和它的测度一集合。 -/
structure PrikryPair_d (ω F T B G : M.Domain) : Prop where
  tree : Tree_d F T
  algebras : M.IsSetFunction I B
  algebraDomain : M.IsDomainOf I T B
  measures : M.IsSetFunction I G
  measureDomain : M.IsDomainOf I T G
  row : ∀ s, M.mem s T → ∃ D A U,
    PrikrySucc_d I ω T s D ∧ M.PairMember I s A B ∧ M.PairMember I s U G ∧
      FilterZF.Rel_ultra_d D A U

/-- 交树的后继集等于左右后继集的交。反向需要同一末项在同一前缀上决定唯一节点。 -/
theoremₛ prikry_succ_inter_l (he : Extensional M) {ω T U C s A B E : M.Domain}
    (read : ∀ t, M.mem t C ↔ M.mem t T ∧ M.mem t U)
    (left : PrikrySucc_d I ω T s A) (right : PrikrySucc_d I ω U s B)
    (cut : ∀ x, M.mem x E ↔ M.mem x A ∧ M.mem x B) : PrikrySucc_d I ω C s E := by
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, ea⟩ := (left x).mp ((cut x).mp hx).1
    obtain ⟨b, hb, eb⟩ := (right x).mp ((cut x).mp hx).2
    have eq := fseq_end_rebuild_l I he ea eb
    exact ⟨a, (read a).mpr ⟨ha, eq.symm ▸ hb⟩, ea⟩
  · rintro ⟨t, ht, end'⟩
    obtain ⟨hT, hU⟩ := (read t).mp ht
    exact (cut x).mpr ⟨(left x).mpr ⟨t, hT, end'⟩, (right x).mpr ⟨t, hU, end'⟩⟩

/-- 实际交树保留旧茎。每个公共后继集的精确交仍属于原节点的容许代数和超滤。 -/
theoremₛ prikry_condition_inter_l (k : M.Models KP) {ω F T B G c C₀ C₁ : M.Domain}
    (pair : PrikryPair_d I ω F T B G) (p : PrikryCondition_d I ω F T G c C₀)
    (q : PrikryCondition_d I ω F T G c C₁) :
    ∃ C, PrikryCondition_d I ω F T G c C ∧
      ∀ s, M.mem s C ↔ M.mem s C₀ ∧ M.mem s C₁ := by
  obtain ⟨C, read⟩ := KP.intersection_exists_d k C₀ C₁
  have tree : Tree_d F C :=
    ⟨fun s hs => p.1.1.1 s ((read s).mp hs).1, fun s hs t ht sub =>
      (read t).mpr ⟨p.1.1.2 s ((read s).mp hs).1 t ht sub,
        q.1.1.2 s ((read s).mp hs).2 t ht sub⟩⟩
  refine ⟨C, ⟨⟨tree, fun s hs => p.1.2.1 s ((read s).mp hs).1,
    (read c).mpr ⟨p.1.2.2.1, q.1.2.2.1⟩,
    fun s hs => p.1.2.2.2 s ((read s).mp hs).1⟩, ?_⟩, read⟩
  intro s hs cs
  obtain ⟨s₀, s₁⟩ := (read s).mp hs
  obtain ⟨U₀, A₀, g₀, r₀, large₀⟩ := p.2 s s₀ cs
  obtain ⟨U₁, A₁, g₁, r₁, large₁⟩ := q.2 s s₁ cs
  obtain ⟨D, B₀, U, _, _, g, measure⟩ := pair.row s (p.1.2.1 s s₀)
  have e₀ := pair.measures.2 s U U₀ g g₀
  subst U₀
  have e₁ := pair.measures.2 s U U₁ g g₁
  subst U₁
  obtain ⟨A, admits, cut⟩ := measure.field.inter A₀ A₁
    (measure.admissible A₀ large₀) (measure.admissible A₁ large₁)
  have a₀ : PrikryLarge_d U A₀ := ⟨A₀, large₀, fun _ hx => hx⟩
  have a₁ : PrikryLarge_d U A₁ := ⟨A₁, large₁, fun _ hx => hx⟩
  obtain ⟨W, hW, WA⟩ := PrikryLarge_d.inter_l measure.base a₀ a₁ cut
  have hA := measure.upward W A hW admits WA
  exact ⟨U, A, g, prikry_succ_inter_l I k.1 read r₀ r₁ cut, hA⟩

theorem PrikryCondition_d.step_above_l {ω F T B G c C s : M.Domain}
    (pair : PrikryPair_d I ω F T B G) (p : PrikryCondition_d I ω F T G c C)
    (hs : M.mem s C) (cs : M.MemberSubset c s) : ∃ x t, M.mem t C ∧ Fseq_end_d I ω t s x := by
  obtain ⟨U, A, g, succ, hA⟩ := p.2 s hs cs
  obtain ⟨D, B₀, V, _, _, gv, measure⟩ := pair.row s (p.1.2.1 s hs)
  have eq := pair.measures.2 s U V g gv
  subst V
  obtain ⟨x, hx⟩ := measure.proper A hA
  obtain ⟨t, ht, end'⟩ := (succ x).mp hx
  exact ⟨x, t, ht, end'⟩

/-- 取内部子树中与新茎可比较的节点，得到保持新茎以上所有后继集的条件。 -/
theoremₛ PrikryCondition_d.cone_l (Z : M.Models ZF) {ω X F T G c C d : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω X F)
    (p : PrikryCondition_d I ω F T G c C) (hd : M.mem d C) (cd : M.MemberSubset c d) :
    ∃ H, PrikryCondition_d I ω F T G d H ∧
      ∀ s, M.mem s H ↔ M.mem s C ∧ (M.MemberSubset d s ∨ M.MemberSubset s d) := by
  obtainₛ H, read := ⟪s ∈ C | d ⊆ s ∨ s ⊆ d⟫
  have tree : Tree_d F H := by
    refine ⟨fun s hs => p.1.1.1 s ((read s).mp hs).1, ?_⟩
    intro s hs t ht ts
    obtain ⟨sC, ds | sd⟩ := (read s).mp hs
    · obtain ⟨_, _, fs⟩ := (space s).mp (p.1.1.1 s sC)
      obtain ⟨n, hn, fd⟩ := (space d).mp (p.1.1.1 d hd)
      obtain ⟨m, hm, ft⟩ := (space t).mp ht
      have ord := hw.isOrdinal (ZF.modelsKP Z)
      exact (read t).mpr ⟨p.1.1.2 s sC t ht ts,
        ds_prefix_compare_l I Z.1 ord hn hm fd ft fs.1 ds ts⟩
    · exact (read t).mpr ⟨p.1.1.2 s sC t ht ts, Or.inr (fun x hx => sd x (ts x hx))⟩
  refine ⟨H, ⟨⟨tree, fun s hs => p.1.2.1 s ((read s).mp hs).1,
    (read d).mpr ⟨hd, Or.inl (fun _ hx => hx)⟩, fun s hs => ((read s).mp hs).2⟩, ?_⟩, read⟩
  intro s hs ds
  obtain ⟨U, A, g, r, large⟩ := p.2 s ((read s).mp hs).1 (fun x hx => ds x (cd x hx))
  refine ⟨U, A, g, ?_, large⟩
  intro x
  refine (r x).trans ⟨?_, ?_⟩
  · rintro ⟨t, ht, end'⟩
    exact ⟨t, (read t).mpr ⟨ht, Or.inl (fun y hy => Fseq_end_d.subset_l I end' y (ds y hy))⟩, end'⟩
  · rintro ⟨t, ht, end'⟩
    exact ⟨t, ((read t).mp ht).1, end'⟩

/-- 每个条件都无末端。茎以下取茎的下一前缀，茎以上用原测度的适当性。 -/
theoremₛ PrikryCondition_d.step_l (Z : M.Models ZF) {ω X F T B G c C s : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω X F)
    (pair : PrikryPair_d I ω F T B G) (p : PrikryCondition_d I ω F T G c C)
    (hs : M.mem s C) : ∃ x t, M.mem t C ∧ Fseq_end_d I ω t s x := by
  rcases p.1.2.2.2 s hs with cs | sc
  · exact PrikryCondition_d.step_above_l I pair p hs cs
  obtain ⟨n, hn, fs⟩ := (space s).mp (p.1.1.1 s hs)
  obtain ⟨m, hm, fc⟩ := (space c).mp (p.1.1.1 c p.1.2.2.1)
  have restrict := (ds_restrict_iff_l I fs fc.1).mpr sc
  let k := ZF.modelsKP Z
  have ordinal := hw.isOrdinal k
  rcases ordinal.compare_eq_l Z.1 hn hm with e | nm | mn
  · subst m
    have same : s = c := restrict.eq Z.1 ((ds_restrict_iff_l I fc fc.1).mpr (fun _ hx => hx))
    exact PrikryCondition_d.step_above_l I pair p hs (fun x hx => same.symm ▸ hx)
  · obtain ⟨j, hj, hjω⟩ := hw.1.2 n hn
    have subset : M.MemberSubset j m := by
      intro i hi
      rcases (hj i).mp hi with hi | h
      · exact (ordinal.mem hm).transitive n nm i hi
      · exact (Z.1.eq_of_same_members i n h).symm ▸ nm
    obtainₛ t, cut := ⟪c ↾ j⟫ using I
    have ft := cut.isSetFunctionFromTo fc subset
    have st := ds_prefix_mono_l I fs ft.1 restrict cut ((ordinal.mem hjω).transitive n hj.predecessor_mem)
    have tc := (ds_restrict_iff_l I ft fc.1).mp cut
    have ht := p.1.1.2 c p.1.2.2.1 t ((space t).mpr ⟨j, hjω, ft⟩) tc
    obtain ⟨x, end'⟩ := (tree_step_iff_l I Z hw hn hjω fs ft).mpr ⟨hj, st⟩
    exact ⟨x, t, ht, end'⟩
  · obtain ⟨x, _, mx⟩ := fs.2.2 m mn
    have mm := fc.input_mem_of_pairMember
      (mx.elim fun q h => ⟨q, h.1, sc q h.2⟩)
    exact (KP.mem_irrefl_d k m mm).elim

end YesMetaZFC.SetTheory.LargeCardinal
